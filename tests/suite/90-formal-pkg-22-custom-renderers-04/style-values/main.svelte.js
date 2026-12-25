import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './a.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ s: "color: red", v: 1, w: "x", o: { style: "a: b" } });
	start(Scene, renderer);
}
export { check } from './renderer.js';
