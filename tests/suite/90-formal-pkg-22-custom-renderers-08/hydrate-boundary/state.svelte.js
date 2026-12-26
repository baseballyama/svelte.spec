export const state = $state({"s":"1","b":false,"version":0});
/** Changes the state. */
export function set(values) {
	Object.assign(state, values);
	state.version += 1;
}
