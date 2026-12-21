import Kitaev.Stages.WordsBase
import Kitaev.Stages.RotorBaseData

/-! Check literal row numbers before grouping the eight equalities. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace Theory.KitaevStrict.JW.Stages.Rotor.Formula
open KitaevPacking KitaevCheck Words Words.Series
open scoped MatrixOrder

private theorem testBaseRow128 : validRow termsBase tableBase 128 = true := by decide +kernel
private theorem testBaseRow129 : validRow termsBase tableBase 129 = true := by decide +kernel
private theorem testBaseRow130 : validRow termsBase tableBase 130 = true := by decide +kernel
private theorem testBaseRow131 : validRow termsBase tableBase 131 = true := by decide +kernel
private theorem testBaseRow132 : validRow termsBase tableBase 132 = true := by decide +kernel
private theorem testBaseRow133 : validRow termsBase tableBase 133 = true := by decide +kernel
private theorem testBaseRow134 : validRow termsBase tableBase 134 = true := by decide +kernel
private theorem testBaseRow135 : validRow termsBase tableBase 135 = true := by decide +kernel

theorem readBase16 :
    every (fun i => validRow termsBase tableBase (8*16+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow128
  · exact testBaseRow129
  · exact testBaseRow130
  · exact testBaseRow131
  · exact testBaseRow132
  · exact testBaseRow133
  · exact testBaseRow134
  · exact testBaseRow135

private theorem testBaseRow136 : validRow termsBase tableBase 136 = true := by decide +kernel
private theorem testBaseRow137 : validRow termsBase tableBase 137 = true := by decide +kernel
private theorem testBaseRow138 : validRow termsBase tableBase 138 = true := by decide +kernel
private theorem testBaseRow139 : validRow termsBase tableBase 139 = true := by decide +kernel
private theorem testBaseRow140 : validRow termsBase tableBase 140 = true := by decide +kernel
private theorem testBaseRow141 : validRow termsBase tableBase 141 = true := by decide +kernel
private theorem testBaseRow142 : validRow termsBase tableBase 142 = true := by decide +kernel
private theorem testBaseRow143 : validRow termsBase tableBase 143 = true := by decide +kernel

theorem readBase17 :
    every (fun i => validRow termsBase tableBase (8*17+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow136
  · exact testBaseRow137
  · exact testBaseRow138
  · exact testBaseRow139
  · exact testBaseRow140
  · exact testBaseRow141
  · exact testBaseRow142
  · exact testBaseRow143

private theorem testBaseRow144 : validRow termsBase tableBase 144 = true := by decide +kernel
private theorem testBaseRow145 : validRow termsBase tableBase 145 = true := by decide +kernel
private theorem testBaseRow146 : validRow termsBase tableBase 146 = true := by decide +kernel
private theorem testBaseRow147 : validRow termsBase tableBase 147 = true := by decide +kernel
private theorem testBaseRow148 : validRow termsBase tableBase 148 = true := by decide +kernel
private theorem testBaseRow149 : validRow termsBase tableBase 149 = true := by decide +kernel
private theorem testBaseRow150 : validRow termsBase tableBase 150 = true := by decide +kernel
private theorem testBaseRow151 : validRow termsBase tableBase 151 = true := by decide +kernel

theorem readBase18 :
    every (fun i => validRow termsBase tableBase (8*18+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow144
  · exact testBaseRow145
  · exact testBaseRow146
  · exact testBaseRow147
  · exact testBaseRow148
  · exact testBaseRow149
  · exact testBaseRow150
  · exact testBaseRow151

private theorem testBaseRow152 : validRow termsBase tableBase 152 = true := by decide +kernel
private theorem testBaseRow153 : validRow termsBase tableBase 153 = true := by decide +kernel
private theorem testBaseRow154 : validRow termsBase tableBase 154 = true := by decide +kernel
private theorem testBaseRow155 : validRow termsBase tableBase 155 = true := by decide +kernel
private theorem testBaseRow156 : validRow termsBase tableBase 156 = true := by decide +kernel
private theorem testBaseRow157 : validRow termsBase tableBase 157 = true := by decide +kernel
private theorem testBaseRow158 : validRow termsBase tableBase 158 = true := by decide +kernel
private theorem testBaseRow159 : validRow termsBase tableBase 159 = true := by decide +kernel

theorem readBase19 :
    every (fun i => validRow termsBase tableBase (8*19+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow152
  · exact testBaseRow153
  · exact testBaseRow154
  · exact testBaseRow155
  · exact testBaseRow156
  · exact testBaseRow157
  · exact testBaseRow158
  · exact testBaseRow159

private theorem testBaseRow160 : validRow termsBase tableBase 160 = true := by decide +kernel
private theorem testBaseRow161 : validRow termsBase tableBase 161 = true := by decide +kernel
private theorem testBaseRow162 : validRow termsBase tableBase 162 = true := by decide +kernel
private theorem testBaseRow163 : validRow termsBase tableBase 163 = true := by decide +kernel
private theorem testBaseRow164 : validRow termsBase tableBase 164 = true := by decide +kernel
private theorem testBaseRow165 : validRow termsBase tableBase 165 = true := by decide +kernel
private theorem testBaseRow166 : validRow termsBase tableBase 166 = true := by decide +kernel
private theorem testBaseRow167 : validRow termsBase tableBase 167 = true := by decide +kernel

theorem readBase20 :
    every (fun i => validRow termsBase tableBase (8*20+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow160
  · exact testBaseRow161
  · exact testBaseRow162
  · exact testBaseRow163
  · exact testBaseRow164
  · exact testBaseRow165
  · exact testBaseRow166
  · exact testBaseRow167

private theorem testBaseRow168 : validRow termsBase tableBase 168 = true := by decide +kernel
private theorem testBaseRow169 : validRow termsBase tableBase 169 = true := by decide +kernel
private theorem testBaseRow170 : validRow termsBase tableBase 170 = true := by decide +kernel
private theorem testBaseRow171 : validRow termsBase tableBase 171 = true := by decide +kernel
private theorem testBaseRow172 : validRow termsBase tableBase 172 = true := by decide +kernel
private theorem testBaseRow173 : validRow termsBase tableBase 173 = true := by decide +kernel
private theorem testBaseRow174 : validRow termsBase tableBase 174 = true := by decide +kernel
private theorem testBaseRow175 : validRow termsBase tableBase 175 = true := by decide +kernel

theorem readBase21 :
    every (fun i => validRow termsBase tableBase (8*21+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow168
  · exact testBaseRow169
  · exact testBaseRow170
  · exact testBaseRow171
  · exact testBaseRow172
  · exact testBaseRow173
  · exact testBaseRow174
  · exact testBaseRow175

private theorem testBaseRow176 : validRow termsBase tableBase 176 = true := by decide +kernel
private theorem testBaseRow177 : validRow termsBase tableBase 177 = true := by decide +kernel
private theorem testBaseRow178 : validRow termsBase tableBase 178 = true := by decide +kernel
private theorem testBaseRow179 : validRow termsBase tableBase 179 = true := by decide +kernel
private theorem testBaseRow180 : validRow termsBase tableBase 180 = true := by decide +kernel
private theorem testBaseRow181 : validRow termsBase tableBase 181 = true := by decide +kernel
private theorem testBaseRow182 : validRow termsBase tableBase 182 = true := by decide +kernel
private theorem testBaseRow183 : validRow termsBase tableBase 183 = true := by decide +kernel

theorem readBase22 :
    every (fun i => validRow termsBase tableBase (8*22+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow176
  · exact testBaseRow177
  · exact testBaseRow178
  · exact testBaseRow179
  · exact testBaseRow180
  · exact testBaseRow181
  · exact testBaseRow182
  · exact testBaseRow183

private theorem testBaseRow184 : validRow termsBase tableBase 184 = true := by decide +kernel
private theorem testBaseRow185 : validRow termsBase tableBase 185 = true := by decide +kernel
private theorem testBaseRow186 : validRow termsBase tableBase 186 = true := by decide +kernel
private theorem testBaseRow187 : validRow termsBase tableBase 187 = true := by decide +kernel
private theorem testBaseRow188 : validRow termsBase tableBase 188 = true := by decide +kernel
private theorem testBaseRow189 : validRow termsBase tableBase 189 = true := by decide +kernel
private theorem testBaseRow190 : validRow termsBase tableBase 190 = true := by decide +kernel
private theorem testBaseRow191 : validRow termsBase tableBase 191 = true := by decide +kernel

theorem readBase23 :
    every (fun i => validRow termsBase tableBase (8*23+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow184
  · exact testBaseRow185
  · exact testBaseRow186
  · exact testBaseRow187
  · exact testBaseRow188
  · exact testBaseRow189
  · exact testBaseRow190
  · exact testBaseRow191

private theorem testBaseRow192 : validRow termsBase tableBase 192 = true := by decide +kernel
private theorem testBaseRow193 : validRow termsBase tableBase 193 = true := by decide +kernel
private theorem testBaseRow194 : validRow termsBase tableBase 194 = true := by decide +kernel
private theorem testBaseRow195 : validRow termsBase tableBase 195 = true := by decide +kernel
private theorem testBaseRow196 : validRow termsBase tableBase 196 = true := by decide +kernel
private theorem testBaseRow197 : validRow termsBase tableBase 197 = true := by decide +kernel
private theorem testBaseRow198 : validRow termsBase tableBase 198 = true := by decide +kernel
private theorem testBaseRow199 : validRow termsBase tableBase 199 = true := by decide +kernel

theorem readBase24 :
    every (fun i => validRow termsBase tableBase (8*24+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow192
  · exact testBaseRow193
  · exact testBaseRow194
  · exact testBaseRow195
  · exact testBaseRow196
  · exact testBaseRow197
  · exact testBaseRow198
  · exact testBaseRow199

private theorem testBaseRow200 : validRow termsBase tableBase 200 = true := by decide +kernel
private theorem testBaseRow201 : validRow termsBase tableBase 201 = true := by decide +kernel
private theorem testBaseRow202 : validRow termsBase tableBase 202 = true := by decide +kernel
private theorem testBaseRow203 : validRow termsBase tableBase 203 = true := by decide +kernel
private theorem testBaseRow204 : validRow termsBase tableBase 204 = true := by decide +kernel
private theorem testBaseRow205 : validRow termsBase tableBase 205 = true := by decide +kernel
private theorem testBaseRow206 : validRow termsBase tableBase 206 = true := by decide +kernel
private theorem testBaseRow207 : validRow termsBase tableBase 207 = true := by decide +kernel

theorem readBase25 :
    every (fun i => validRow termsBase tableBase (8*25+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow200
  · exact testBaseRow201
  · exact testBaseRow202
  · exact testBaseRow203
  · exact testBaseRow204
  · exact testBaseRow205
  · exact testBaseRow206
  · exact testBaseRow207

private theorem testBaseRow208 : validRow termsBase tableBase 208 = true := by decide +kernel
private theorem testBaseRow209 : validRow termsBase tableBase 209 = true := by decide +kernel
private theorem testBaseRow210 : validRow termsBase tableBase 210 = true := by decide +kernel
private theorem testBaseRow211 : validRow termsBase tableBase 211 = true := by decide +kernel
private theorem testBaseRow212 : validRow termsBase tableBase 212 = true := by decide +kernel
private theorem testBaseRow213 : validRow termsBase tableBase 213 = true := by decide +kernel
private theorem testBaseRow214 : validRow termsBase tableBase 214 = true := by decide +kernel
private theorem testBaseRow215 : validRow termsBase tableBase 215 = true := by decide +kernel

theorem readBase26 :
    every (fun i => validRow termsBase tableBase (8*26+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow208
  · exact testBaseRow209
  · exact testBaseRow210
  · exact testBaseRow211
  · exact testBaseRow212
  · exact testBaseRow213
  · exact testBaseRow214
  · exact testBaseRow215

private theorem testBaseRow216 : validRow termsBase tableBase 216 = true := by decide +kernel
private theorem testBaseRow217 : validRow termsBase tableBase 217 = true := by decide +kernel
private theorem testBaseRow218 : validRow termsBase tableBase 218 = true := by decide +kernel
private theorem testBaseRow219 : validRow termsBase tableBase 219 = true := by decide +kernel
private theorem testBaseRow220 : validRow termsBase tableBase 220 = true := by decide +kernel
private theorem testBaseRow221 : validRow termsBase tableBase 221 = true := by decide +kernel
private theorem testBaseRow222 : validRow termsBase tableBase 222 = true := by decide +kernel
private theorem testBaseRow223 : validRow termsBase tableBase 223 = true := by decide +kernel

theorem readBase27 :
    every (fun i => validRow termsBase tableBase (8*27+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow216
  · exact testBaseRow217
  · exact testBaseRow218
  · exact testBaseRow219
  · exact testBaseRow220
  · exact testBaseRow221
  · exact testBaseRow222
  · exact testBaseRow223

private theorem testBaseRow224 : validRow termsBase tableBase 224 = true := by decide +kernel
private theorem testBaseRow225 : validRow termsBase tableBase 225 = true := by decide +kernel
private theorem testBaseRow226 : validRow termsBase tableBase 226 = true := by decide +kernel
private theorem testBaseRow227 : validRow termsBase tableBase 227 = true := by decide +kernel
private theorem testBaseRow228 : validRow termsBase tableBase 228 = true := by decide +kernel
private theorem testBaseRow229 : validRow termsBase tableBase 229 = true := by decide +kernel
private theorem testBaseRow230 : validRow termsBase tableBase 230 = true := by decide +kernel
private theorem testBaseRow231 : validRow termsBase tableBase 231 = true := by decide +kernel

theorem readBase28 :
    every (fun i => validRow termsBase tableBase (8*28+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow224
  · exact testBaseRow225
  · exact testBaseRow226
  · exact testBaseRow227
  · exact testBaseRow228
  · exact testBaseRow229
  · exact testBaseRow230
  · exact testBaseRow231

private theorem testBaseRow232 : validRow termsBase tableBase 232 = true := by decide +kernel
private theorem testBaseRow233 : validRow termsBase tableBase 233 = true := by decide +kernel
private theorem testBaseRow234 : validRow termsBase tableBase 234 = true := by decide +kernel
private theorem testBaseRow235 : validRow termsBase tableBase 235 = true := by decide +kernel
private theorem testBaseRow236 : validRow termsBase tableBase 236 = true := by decide +kernel
private theorem testBaseRow237 : validRow termsBase tableBase 237 = true := by decide +kernel
private theorem testBaseRow238 : validRow termsBase tableBase 238 = true := by decide +kernel
private theorem testBaseRow239 : validRow termsBase tableBase 239 = true := by decide +kernel

theorem readBase29 :
    every (fun i => validRow termsBase tableBase (8*29+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow232
  · exact testBaseRow233
  · exact testBaseRow234
  · exact testBaseRow235
  · exact testBaseRow236
  · exact testBaseRow237
  · exact testBaseRow238
  · exact testBaseRow239

private theorem testBaseRow240 : validRow termsBase tableBase 240 = true := by decide +kernel
private theorem testBaseRow241 : validRow termsBase tableBase 241 = true := by decide +kernel
private theorem testBaseRow242 : validRow termsBase tableBase 242 = true := by decide +kernel
private theorem testBaseRow243 : validRow termsBase tableBase 243 = true := by decide +kernel
private theorem testBaseRow244 : validRow termsBase tableBase 244 = true := by decide +kernel
private theorem testBaseRow245 : validRow termsBase tableBase 245 = true := by decide +kernel
private theorem testBaseRow246 : validRow termsBase tableBase 246 = true := by decide +kernel
private theorem testBaseRow247 : validRow termsBase tableBase 247 = true := by decide +kernel

theorem readBase30 :
    every (fun i => validRow termsBase tableBase (8*30+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow240
  · exact testBaseRow241
  · exact testBaseRow242
  · exact testBaseRow243
  · exact testBaseRow244
  · exact testBaseRow245
  · exact testBaseRow246
  · exact testBaseRow247

private theorem testBaseRow248 : validRow termsBase tableBase 248 = true := by decide +kernel
private theorem testBaseRow249 : validRow termsBase tableBase 249 = true := by decide +kernel
private theorem testBaseRow250 : validRow termsBase tableBase 250 = true := by decide +kernel
private theorem testBaseRow251 : validRow termsBase tableBase 251 = true := by decide +kernel
private theorem testBaseRow252 : validRow termsBase tableBase 252 = true := by decide +kernel
private theorem testBaseRow253 : validRow termsBase tableBase 253 = true := by decide +kernel
private theorem testBaseRow254 : validRow termsBase tableBase 254 = true := by decide +kernel
private theorem testBaseRow255 : validRow termsBase tableBase 255 = true := by decide +kernel

theorem readBase31 :
    every (fun i => validRow termsBase tableBase (8*31+i)) 8 = true := by
  rw [every_eq]
  intro i hi
  interval_cases i
  · exact testBaseRow248
  · exact testBaseRow249
  · exact testBaseRow250
  · exact testBaseRow251
  · exact testBaseRow252
  · exact testBaseRow253
  · exact testBaseRow254
  · exact testBaseRow255

end Theory.KitaevStrict.JW.Stages.Rotor.Formula
