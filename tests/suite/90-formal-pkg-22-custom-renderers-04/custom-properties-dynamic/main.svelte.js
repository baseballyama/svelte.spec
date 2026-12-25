import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import Same from './Same.svelte';
import Dom from './Dom.svelte';
import Other from './Other.svelte';
import renderer from './a.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ C: Same, D: Dom, v: 1, w: 1 });
	start(Scene, renderer);
}
export { check } from './renderer.js';
export { Same, Dom, Other };
