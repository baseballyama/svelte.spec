import * as svelte from 'svelte';
import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import { F } from './functions.js';

let instance;
export const set = (values) => Object.assign(state, values);
export function run() {
	set({ h: undefined, k: F[2], v: 0, o: { onping: null, onclick: F[3] }, w: { onclick: F[0] }, f: null, g: F[13], t: "other", xs: [2, 1] });
	instance = start(Scene, null);
}
export const unmount = () => svelte.unmount(instance);
export { check } from './renderer.js';
export { F };
