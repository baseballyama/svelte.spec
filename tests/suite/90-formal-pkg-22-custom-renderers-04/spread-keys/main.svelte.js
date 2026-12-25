import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './a.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: 1, o: { a: 1, "$$x": 1, "$$": 2, "$y": 3, On: 4, ON: 6, Onclick: 7, ONX: 8, oN1: 9, "a:B": [1], n: 0, f: false, e: "", on: 5 } });
	start(Scene, renderer);
}
export { check } from './renderer.js';
