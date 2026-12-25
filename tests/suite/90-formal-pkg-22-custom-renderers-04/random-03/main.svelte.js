import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './a.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: "", w: "", c: { l: 0, m: 1 }, s: undefined, o: { style: "s: t; x: 5" }, xs: [1] });
	start(Scene, renderer);
}
export { check } from './renderer.js';
