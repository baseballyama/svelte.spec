import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import renderer from './a.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ c: "k", v: 1, t: "dyn", o: { class: "z" } });
	start(Scene, renderer);
}
export { check } from './renderer.js';
