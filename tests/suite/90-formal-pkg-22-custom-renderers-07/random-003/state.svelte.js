export const state = $state({ s: "g9", t: "x0", b: true, c: false, l: ["i2","i5","i4"], e: false, f: false });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
