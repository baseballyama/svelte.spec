import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';

export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: "red", w: 1 });
	start(Scene, null);
}
export { check } from './renderer.js';
