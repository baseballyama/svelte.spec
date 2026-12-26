export const state = $state({"s":"m3","b":false,"c":false,"l":["p","o","m"],"k":["p","o"],"version":0});
/** Changes the state. */
export function set(values) {
	Object.assign(state, values);
	state.version += 1;
}
