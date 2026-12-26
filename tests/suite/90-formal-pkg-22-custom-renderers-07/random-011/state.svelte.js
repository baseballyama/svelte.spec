export const state = $state({ s: "u6", t: "v1", b: true, c: false, l: ["i5"], e: false, f: false });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
