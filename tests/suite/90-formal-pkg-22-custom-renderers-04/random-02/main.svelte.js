import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './b.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: null, w: "cD", c: { l: 0, m: 1 }, s: "--q: r; x : 2 !important", o: { "$$a": 1, p: null, On: 2 }, xs: [1] });
	start(Scene, renderer);
}
export { check } from './renderer.js';
