export const state = $state({ s: "m8", t: "k1", b: true, c: false, l: ["i3","i1"], e: false, f: false });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
