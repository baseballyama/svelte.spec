import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './a.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: 1, o: { a: 2, b: 2, c: 2 }, w: { b: 3, class: ["m", { n: 1 }], style: "u: v" } });
	start(Scene, renderer);
}
export { check } from './renderer.js';
