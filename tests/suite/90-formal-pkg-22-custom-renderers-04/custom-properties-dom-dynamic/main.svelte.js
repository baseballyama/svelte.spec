import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import Cus from './Cus.svelte';
import Dom from './Dom.svelte';
import Oth from './Oth.svelte';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ C: Cus, D: Dom, v: 1 });
	start(Scene, null);
}
export { check } from './renderer.js';
export { Cus, Dom, Oth };
