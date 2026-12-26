export const state = $state({ s: "1", b: true, l: ["p","q"] });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
