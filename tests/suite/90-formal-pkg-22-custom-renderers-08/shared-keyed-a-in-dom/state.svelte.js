export const state = $state({"l":["p","q","r"],"s":"1","version":0});
/** Changes the state. */
export function set(values) {
	Object.assign(state, values);
	state.version += 1;
}
