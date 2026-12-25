import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './a.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: "red", w: 1, xs: [1, 2] });
	start(Scene, renderer);
}
export { check } from './renderer.js';
