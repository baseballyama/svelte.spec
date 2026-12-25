import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './a.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: "a", w: null, c: "k l", s: "X:3", o: { "$$a": 1, p: null, On: 2 }, xs: [2, 1] });
	start(Scene, renderer);
}
export { check } from './renderer.js';
