import * as svelte from 'svelte';
import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import { F } from './functions.js';
import renderer from './a.js';

let instance;
export const set = (values) => Object.assign(state, values);
export function run() {
	set({ h: F[0], k: null, v: 2, o: { onping: F[2], onclickcapture: F[0] }, w: { onclick: null, onping: undefined }, f: F[11], g: F[11], t: "other", xs: [] });
	instance = start(Scene, renderer);
}
export const unmount = () => svelte.unmount(instance);
export { check } from './renderer.js';
export { F };
