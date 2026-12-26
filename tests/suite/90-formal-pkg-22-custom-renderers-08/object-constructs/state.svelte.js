export const state = $state({"s":"1","u":"p","w":null,"b":false,"l":["p","q"],"version":0});
/** Changes the state. */
export function set(values) {
	Object.assign(state, values);
	state.version += 1;
}
