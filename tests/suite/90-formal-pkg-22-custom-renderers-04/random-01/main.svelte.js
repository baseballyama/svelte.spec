import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './b.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: 1, w: null, c: ["m", { k: 1 }], s: null, o: { "$$a": 1, p: null, On: 2 }, xs: [1] });
	start(Scene, renderer);
}
export { check } from './renderer.js';
