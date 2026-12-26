export const state = $state({ s: "h1", t: "z4", b: false, c: true, l: ["i4"], e: false, f: false });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
