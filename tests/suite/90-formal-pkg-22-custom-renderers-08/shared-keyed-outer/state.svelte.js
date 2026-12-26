export const state = $state({"l":["p","q"],"k":["v","w"],"b":true,"version":0});
/** Changes the state. */
export function set(values) {
	Object.assign(state, values);
	state.version += 1;
}
