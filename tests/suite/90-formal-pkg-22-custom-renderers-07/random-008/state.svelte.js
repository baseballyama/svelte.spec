export const state = $state({ s: "r0", t: "u0", b: true, c: false, l: ["i2","i1","i3"], e: false, f: false });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
