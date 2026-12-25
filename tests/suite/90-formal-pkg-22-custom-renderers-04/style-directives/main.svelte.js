import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './a.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: "blue", w: 1, s: "color: green; --Cc: 1; e: f", o: { style: "color: a; e: f" } });
	start(Scene, renderer);
}
export { check } from './renderer.js';
