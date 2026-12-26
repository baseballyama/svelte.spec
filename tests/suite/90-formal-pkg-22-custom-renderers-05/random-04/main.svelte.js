import * as svelte from 'svelte';
import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import { F } from './functions.js';
import renderer from './b.js';

let instance;
export const set = (values) => Object.assign(state, values);
export function run() {
	set({ h: null, k: F[2], v: 1, o: {}, w: {}, f: F[11], g: F[11], t: "dyn", xs: [] });
	instance = start(Scene, renderer);
}
export const unmount = () => svelte.unmount(instance);
export { check } from './renderer.js';
export { F };
