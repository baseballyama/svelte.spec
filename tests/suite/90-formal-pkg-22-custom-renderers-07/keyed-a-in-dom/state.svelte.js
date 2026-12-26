export const state = $state({ l: ["p","q","r"], s: "1" });
/** Changes the state. */
export function set(values) {
	for (const [x, value] of Object.entries(values)) {
		state[x] = value;
	}
}
