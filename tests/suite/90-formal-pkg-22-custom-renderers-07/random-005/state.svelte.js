export const state = $state({ s: "e5", t: "a2", b: true, c: false, l: [], e: false, f: false });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
