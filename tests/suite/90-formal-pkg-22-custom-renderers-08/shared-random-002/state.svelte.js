export const state = $state({"s":"h4","b":true,"c":false,"l":["o","m"],"k":["o","m"],"version":0});
/** Changes the state. */
export function set(values) {
	Object.assign(state, values);
	state.version += 1;
}
