export const state = $state({ s: "1", b: false, l: ["p"] });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
