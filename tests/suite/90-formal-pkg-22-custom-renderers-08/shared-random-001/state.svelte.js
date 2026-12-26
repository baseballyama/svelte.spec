export const state = $state({"s":"c5","b":false,"c":false,"l":["n","o","p","m"],"k":["m","n","o"],"version":0});
/** Changes the state. */
export function set(values) {
	Object.assign(state, values);
	state.version += 1;
}
