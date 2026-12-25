import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './a.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: false, w: "b", c: ["m", { k: 1 }], s: null, o: { style: "s: t; x: 5" }, xs: [1, 2, 3] });
	start(Scene, renderer);
}
export { check } from './renderer.js';
