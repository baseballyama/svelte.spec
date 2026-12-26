export const state = $state({ s: "j9", t: "c2", b: false, c: false, l: ["i4","i5","i1","i2"], e: false, f: false });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
