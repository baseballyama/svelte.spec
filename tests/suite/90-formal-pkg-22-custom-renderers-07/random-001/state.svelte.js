export const state = $state({ s: "l4", t: "w8", b: true, c: true, l: ["i2","i5","i1"], e: false, f: false });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
