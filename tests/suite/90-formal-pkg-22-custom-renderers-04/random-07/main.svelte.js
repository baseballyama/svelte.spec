import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './a.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: false, w: null, c: ["m", { k: 1 }], s: "a: b", o: {}, xs: [1] });
	start(Scene, renderer);
}
export { check } from './renderer.js';
