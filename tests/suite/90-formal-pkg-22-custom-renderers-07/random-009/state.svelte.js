export const state = $state({ s: "u1", t: "n3", b: true, c: false, l: ["i1","i3"], e: false, f: false });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
