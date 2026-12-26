export const state = $state({"s":"x5","b":true,"c":true,"l":["n","o","p","m"],"k":["n","o","p"],"version":0});
/** Changes the state. */
export function set(values) {
	Object.assign(state, values);
	state.version += 1;
}
