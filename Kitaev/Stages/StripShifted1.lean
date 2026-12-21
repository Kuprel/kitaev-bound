import Kitaev.Stages.WordsShifted
import Kitaev.Stages.RotorShiftedData

/-! Check literal row numbers before grouping the eight equalities. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

private theorem testShiftedRow128 : validRow termsShifted tableShifted 128 = true := by decide +kernel
private theorem testShiftedRow129 : validRow termsShifted tableShifted 129 = true := by decide +kernel
private theorem testShiftedRow130 : validRow termsShifted tableShifted 130 = true := by decide +kernel
private theorem testShiftedRow131 : validRow termsShifted tableShifted 131 = true := by decide +kernel
private theorem testShiftedRow132 : validRow termsShifted tableShifted 132 = true := by decide +kernel
private theorem testShiftedRow133 : validRow termsShifted tableShifted 133 = true := by decide +kernel
private theorem testShiftedRow134 : validRow termsShifted tableShifted 134 = true := by decide +kernel
private theorem testShiftedRow135 : validRow termsShifted tableShifted 135 = true := by decide +kernel

theorem readShifted16 :
    every (fun i => validRow termsShifted tableShifted (8*16+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow128
  · exact testShiftedRow129
  · exact testShiftedRow130
  · exact testShiftedRow131
  · exact testShiftedRow132
  · exact testShiftedRow133
  · exact testShiftedRow134
  · exact testShiftedRow135

private theorem testShiftedRow136 : validRow termsShifted tableShifted 136 = true := by decide +kernel
private theorem testShiftedRow137 : validRow termsShifted tableShifted 137 = true := by decide +kernel
private theorem testShiftedRow138 : validRow termsShifted tableShifted 138 = true := by decide +kernel
private theorem testShiftedRow139 : validRow termsShifted tableShifted 139 = true := by decide +kernel
private theorem testShiftedRow140 : validRow termsShifted tableShifted 140 = true := by decide +kernel
private theorem testShiftedRow141 : validRow termsShifted tableShifted 141 = true := by decide +kernel
private theorem testShiftedRow142 : validRow termsShifted tableShifted 142 = true := by decide +kernel
private theorem testShiftedRow143 : validRow termsShifted tableShifted 143 = true := by decide +kernel

theorem readShifted17 :
    every (fun i => validRow termsShifted tableShifted (8*17+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow136
  · exact testShiftedRow137
  · exact testShiftedRow138
  · exact testShiftedRow139
  · exact testShiftedRow140
  · exact testShiftedRow141
  · exact testShiftedRow142
  · exact testShiftedRow143

private theorem testShiftedRow144 : validRow termsShifted tableShifted 144 = true := by decide +kernel
private theorem testShiftedRow145 : validRow termsShifted tableShifted 145 = true := by decide +kernel
private theorem testShiftedRow146 : validRow termsShifted tableShifted 146 = true := by decide +kernel
private theorem testShiftedRow147 : validRow termsShifted tableShifted 147 = true := by decide +kernel
private theorem testShiftedRow148 : validRow termsShifted tableShifted 148 = true := by decide +kernel
private theorem testShiftedRow149 : validRow termsShifted tableShifted 149 = true := by decide +kernel
private theorem testShiftedRow150 : validRow termsShifted tableShifted 150 = true := by decide +kernel
private theorem testShiftedRow151 : validRow termsShifted tableShifted 151 = true := by decide +kernel

theorem readShifted18 :
    every (fun i => validRow termsShifted tableShifted (8*18+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow144
  · exact testShiftedRow145
  · exact testShiftedRow146
  · exact testShiftedRow147
  · exact testShiftedRow148
  · exact testShiftedRow149
  · exact testShiftedRow150
  · exact testShiftedRow151

private theorem testShiftedRow152 : validRow termsShifted tableShifted 152 = true := by decide +kernel
private theorem testShiftedRow153 : validRow termsShifted tableShifted 153 = true := by decide +kernel
private theorem testShiftedRow154 : validRow termsShifted tableShifted 154 = true := by decide +kernel
private theorem testShiftedRow155 : validRow termsShifted tableShifted 155 = true := by decide +kernel
private theorem testShiftedRow156 : validRow termsShifted tableShifted 156 = true := by decide +kernel
private theorem testShiftedRow157 : validRow termsShifted tableShifted 157 = true := by decide +kernel
private theorem testShiftedRow158 : validRow termsShifted tableShifted 158 = true := by decide +kernel
private theorem testShiftedRow159 : validRow termsShifted tableShifted 159 = true := by decide +kernel

theorem readShifted19 :
    every (fun i => validRow termsShifted tableShifted (8*19+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow152
  · exact testShiftedRow153
  · exact testShiftedRow154
  · exact testShiftedRow155
  · exact testShiftedRow156
  · exact testShiftedRow157
  · exact testShiftedRow158
  · exact testShiftedRow159

private theorem testShiftedRow160 : validRow termsShifted tableShifted 160 = true := by decide +kernel
private theorem testShiftedRow161 : validRow termsShifted tableShifted 161 = true := by decide +kernel
private theorem testShiftedRow162 : validRow termsShifted tableShifted 162 = true := by decide +kernel
private theorem testShiftedRow163 : validRow termsShifted tableShifted 163 = true := by decide +kernel
private theorem testShiftedRow164 : validRow termsShifted tableShifted 164 = true := by decide +kernel
private theorem testShiftedRow165 : validRow termsShifted tableShifted 165 = true := by decide +kernel
private theorem testShiftedRow166 : validRow termsShifted tableShifted 166 = true := by decide +kernel
private theorem testShiftedRow167 : validRow termsShifted tableShifted 167 = true := by decide +kernel

theorem readShifted20 :
    every (fun i => validRow termsShifted tableShifted (8*20+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow160
  · exact testShiftedRow161
  · exact testShiftedRow162
  · exact testShiftedRow163
  · exact testShiftedRow164
  · exact testShiftedRow165
  · exact testShiftedRow166
  · exact testShiftedRow167

private theorem testShiftedRow168 : validRow termsShifted tableShifted 168 = true := by decide +kernel
private theorem testShiftedRow169 : validRow termsShifted tableShifted 169 = true := by decide +kernel
private theorem testShiftedRow170 : validRow termsShifted tableShifted 170 = true := by decide +kernel
private theorem testShiftedRow171 : validRow termsShifted tableShifted 171 = true := by decide +kernel
private theorem testShiftedRow172 : validRow termsShifted tableShifted 172 = true := by decide +kernel
private theorem testShiftedRow173 : validRow termsShifted tableShifted 173 = true := by decide +kernel
private theorem testShiftedRow174 : validRow termsShifted tableShifted 174 = true := by decide +kernel
private theorem testShiftedRow175 : validRow termsShifted tableShifted 175 = true := by decide +kernel

theorem readShifted21 :
    every (fun i => validRow termsShifted tableShifted (8*21+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow168
  · exact testShiftedRow169
  · exact testShiftedRow170
  · exact testShiftedRow171
  · exact testShiftedRow172
  · exact testShiftedRow173
  · exact testShiftedRow174
  · exact testShiftedRow175

private theorem testShiftedRow176 : validRow termsShifted tableShifted 176 = true := by decide +kernel
private theorem testShiftedRow177 : validRow termsShifted tableShifted 177 = true := by decide +kernel
private theorem testShiftedRow178 : validRow termsShifted tableShifted 178 = true := by decide +kernel
private theorem testShiftedRow179 : validRow termsShifted tableShifted 179 = true := by decide +kernel
private theorem testShiftedRow180 : validRow termsShifted tableShifted 180 = true := by decide +kernel
private theorem testShiftedRow181 : validRow termsShifted tableShifted 181 = true := by decide +kernel
private theorem testShiftedRow182 : validRow termsShifted tableShifted 182 = true := by decide +kernel
private theorem testShiftedRow183 : validRow termsShifted tableShifted 183 = true := by decide +kernel

theorem readShifted22 :
    every (fun i => validRow termsShifted tableShifted (8*22+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow176
  · exact testShiftedRow177
  · exact testShiftedRow178
  · exact testShiftedRow179
  · exact testShiftedRow180
  · exact testShiftedRow181
  · exact testShiftedRow182
  · exact testShiftedRow183

private theorem testShiftedRow184 : validRow termsShifted tableShifted 184 = true := by decide +kernel
private theorem testShiftedRow185 : validRow termsShifted tableShifted 185 = true := by decide +kernel
private theorem testShiftedRow186 : validRow termsShifted tableShifted 186 = true := by decide +kernel
private theorem testShiftedRow187 : validRow termsShifted tableShifted 187 = true := by decide +kernel
private theorem testShiftedRow188 : validRow termsShifted tableShifted 188 = true := by decide +kernel
private theorem testShiftedRow189 : validRow termsShifted tableShifted 189 = true := by decide +kernel
private theorem testShiftedRow190 : validRow termsShifted tableShifted 190 = true := by decide +kernel
private theorem testShiftedRow191 : validRow termsShifted tableShifted 191 = true := by decide +kernel

theorem readShifted23 :
    every (fun i => validRow termsShifted tableShifted (8*23+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow184
  · exact testShiftedRow185
  · exact testShiftedRow186
  · exact testShiftedRow187
  · exact testShiftedRow188
  · exact testShiftedRow189
  · exact testShiftedRow190
  · exact testShiftedRow191

private theorem testShiftedRow192 : validRow termsShifted tableShifted 192 = true := by decide +kernel
private theorem testShiftedRow193 : validRow termsShifted tableShifted 193 = true := by decide +kernel
private theorem testShiftedRow194 : validRow termsShifted tableShifted 194 = true := by decide +kernel
private theorem testShiftedRow195 : validRow termsShifted tableShifted 195 = true := by decide +kernel
private theorem testShiftedRow196 : validRow termsShifted tableShifted 196 = true := by decide +kernel
private theorem testShiftedRow197 : validRow termsShifted tableShifted 197 = true := by decide +kernel
private theorem testShiftedRow198 : validRow termsShifted tableShifted 198 = true := by decide +kernel
private theorem testShiftedRow199 : validRow termsShifted tableShifted 199 = true := by decide +kernel

theorem readShifted24 :
    every (fun i => validRow termsShifted tableShifted (8*24+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow192
  · exact testShiftedRow193
  · exact testShiftedRow194
  · exact testShiftedRow195
  · exact testShiftedRow196
  · exact testShiftedRow197
  · exact testShiftedRow198
  · exact testShiftedRow199

private theorem testShiftedRow200 : validRow termsShifted tableShifted 200 = true := by decide +kernel
private theorem testShiftedRow201 : validRow termsShifted tableShifted 201 = true := by decide +kernel
private theorem testShiftedRow202 : validRow termsShifted tableShifted 202 = true := by decide +kernel
private theorem testShiftedRow203 : validRow termsShifted tableShifted 203 = true := by decide +kernel
private theorem testShiftedRow204 : validRow termsShifted tableShifted 204 = true := by decide +kernel
private theorem testShiftedRow205 : validRow termsShifted tableShifted 205 = true := by decide +kernel
private theorem testShiftedRow206 : validRow termsShifted tableShifted 206 = true := by decide +kernel
private theorem testShiftedRow207 : validRow termsShifted tableShifted 207 = true := by decide +kernel

theorem readShifted25 :
    every (fun i => validRow termsShifted tableShifted (8*25+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow200
  · exact testShiftedRow201
  · exact testShiftedRow202
  · exact testShiftedRow203
  · exact testShiftedRow204
  · exact testShiftedRow205
  · exact testShiftedRow206
  · exact testShiftedRow207

private theorem testShiftedRow208 : validRow termsShifted tableShifted 208 = true := by decide +kernel
private theorem testShiftedRow209 : validRow termsShifted tableShifted 209 = true := by decide +kernel
private theorem testShiftedRow210 : validRow termsShifted tableShifted 210 = true := by decide +kernel
private theorem testShiftedRow211 : validRow termsShifted tableShifted 211 = true := by decide +kernel
private theorem testShiftedRow212 : validRow termsShifted tableShifted 212 = true := by decide +kernel
private theorem testShiftedRow213 : validRow termsShifted tableShifted 213 = true := by decide +kernel
private theorem testShiftedRow214 : validRow termsShifted tableShifted 214 = true := by decide +kernel
private theorem testShiftedRow215 : validRow termsShifted tableShifted 215 = true := by decide +kernel

theorem readShifted26 :
    every (fun i => validRow termsShifted tableShifted (8*26+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow208
  · exact testShiftedRow209
  · exact testShiftedRow210
  · exact testShiftedRow211
  · exact testShiftedRow212
  · exact testShiftedRow213
  · exact testShiftedRow214
  · exact testShiftedRow215

private theorem testShiftedRow216 : validRow termsShifted tableShifted 216 = true := by decide +kernel
private theorem testShiftedRow217 : validRow termsShifted tableShifted 217 = true := by decide +kernel
private theorem testShiftedRow218 : validRow termsShifted tableShifted 218 = true := by decide +kernel
private theorem testShiftedRow219 : validRow termsShifted tableShifted 219 = true := by decide +kernel
private theorem testShiftedRow220 : validRow termsShifted tableShifted 220 = true := by decide +kernel
private theorem testShiftedRow221 : validRow termsShifted tableShifted 221 = true := by decide +kernel
private theorem testShiftedRow222 : validRow termsShifted tableShifted 222 = true := by decide +kernel
private theorem testShiftedRow223 : validRow termsShifted tableShifted 223 = true := by decide +kernel

theorem readShifted27 :
    every (fun i => validRow termsShifted tableShifted (8*27+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow216
  · exact testShiftedRow217
  · exact testShiftedRow218
  · exact testShiftedRow219
  · exact testShiftedRow220
  · exact testShiftedRow221
  · exact testShiftedRow222
  · exact testShiftedRow223

private theorem testShiftedRow224 : validRow termsShifted tableShifted 224 = true := by decide +kernel
private theorem testShiftedRow225 : validRow termsShifted tableShifted 225 = true := by decide +kernel
private theorem testShiftedRow226 : validRow termsShifted tableShifted 226 = true := by decide +kernel
private theorem testShiftedRow227 : validRow termsShifted tableShifted 227 = true := by decide +kernel
private theorem testShiftedRow228 : validRow termsShifted tableShifted 228 = true := by decide +kernel
private theorem testShiftedRow229 : validRow termsShifted tableShifted 229 = true := by decide +kernel
private theorem testShiftedRow230 : validRow termsShifted tableShifted 230 = true := by decide +kernel
private theorem testShiftedRow231 : validRow termsShifted tableShifted 231 = true := by decide +kernel

theorem readShifted28 :
    every (fun i => validRow termsShifted tableShifted (8*28+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow224
  · exact testShiftedRow225
  · exact testShiftedRow226
  · exact testShiftedRow227
  · exact testShiftedRow228
  · exact testShiftedRow229
  · exact testShiftedRow230
  · exact testShiftedRow231

private theorem testShiftedRow232 : validRow termsShifted tableShifted 232 = true := by decide +kernel
private theorem testShiftedRow233 : validRow termsShifted tableShifted 233 = true := by decide +kernel
private theorem testShiftedRow234 : validRow termsShifted tableShifted 234 = true := by decide +kernel
private theorem testShiftedRow235 : validRow termsShifted tableShifted 235 = true := by decide +kernel
private theorem testShiftedRow236 : validRow termsShifted tableShifted 236 = true := by decide +kernel
private theorem testShiftedRow237 : validRow termsShifted tableShifted 237 = true := by decide +kernel
private theorem testShiftedRow238 : validRow termsShifted tableShifted 238 = true := by decide +kernel
private theorem testShiftedRow239 : validRow termsShifted tableShifted 239 = true := by decide +kernel

theorem readShifted29 :
    every (fun i => validRow termsShifted tableShifted (8*29+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow232
  · exact testShiftedRow233
  · exact testShiftedRow234
  · exact testShiftedRow235
  · exact testShiftedRow236
  · exact testShiftedRow237
  · exact testShiftedRow238
  · exact testShiftedRow239

private theorem testShiftedRow240 : validRow termsShifted tableShifted 240 = true := by decide +kernel
private theorem testShiftedRow241 : validRow termsShifted tableShifted 241 = true := by decide +kernel
private theorem testShiftedRow242 : validRow termsShifted tableShifted 242 = true := by decide +kernel
private theorem testShiftedRow243 : validRow termsShifted tableShifted 243 = true := by decide +kernel
private theorem testShiftedRow244 : validRow termsShifted tableShifted 244 = true := by decide +kernel
private theorem testShiftedRow245 : validRow termsShifted tableShifted 245 = true := by decide +kernel
private theorem testShiftedRow246 : validRow termsShifted tableShifted 246 = true := by decide +kernel
private theorem testShiftedRow247 : validRow termsShifted tableShifted 247 = true := by decide +kernel

theorem readShifted30 :
    every (fun i => validRow termsShifted tableShifted (8*30+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow240
  · exact testShiftedRow241
  · exact testShiftedRow242
  · exact testShiftedRow243
  · exact testShiftedRow244
  · exact testShiftedRow245
  · exact testShiftedRow246
  · exact testShiftedRow247

private theorem testShiftedRow248 : validRow termsShifted tableShifted 248 = true := by decide +kernel
private theorem testShiftedRow249 : validRow termsShifted tableShifted 249 = true := by decide +kernel
private theorem testShiftedRow250 : validRow termsShifted tableShifted 250 = true := by decide +kernel
private theorem testShiftedRow251 : validRow termsShifted tableShifted 251 = true := by decide +kernel
private theorem testShiftedRow252 : validRow termsShifted tableShifted 252 = true := by decide +kernel
private theorem testShiftedRow253 : validRow termsShifted tableShifted 253 = true := by decide +kernel
private theorem testShiftedRow254 : validRow termsShifted tableShifted 254 = true := by decide +kernel
private theorem testShiftedRow255 : validRow termsShifted tableShifted 255 = true := by decide +kernel

theorem readShifted31 :
    every (fun i => validRow termsShifted tableShifted (8*31+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testShiftedRow248
  · exact testShiftedRow249
  · exact testShiftedRow250
  · exact testShiftedRow251
  · exact testShiftedRow252
  · exact testShiftedRow253
  · exact testShiftedRow254
  · exact testShiftedRow255

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
