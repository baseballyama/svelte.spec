export const state = $state({"s":"d0","b":false,"c":false,"l":["p","n","m"],"k":["o","p"],"version":0});
/** Changes the state. */
export function set(values) {
	Object.assign(state, values);
	state.version += 1;
}
