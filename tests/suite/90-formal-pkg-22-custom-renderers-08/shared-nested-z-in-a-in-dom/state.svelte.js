export const state = $state({"l":["p","q","r"],"b":false,"version":0});
/** Changes the state. */
export function set(values) {
	Object.assign(state, values);
	state.version += 1;
}
