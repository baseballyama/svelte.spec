export const state = $state({"s":"y7","b":false,"c":false,"l":["o","p"],"k":["n","m","p"],"version":0});
/** Changes the state. */
export function set(values) {
	Object.assign(state, values);
	state.version += 1;
}
