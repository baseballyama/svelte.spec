import * as svelte from 'svelte';
import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import { F } from './functions.js';
import renderer from './a.js';

let instance;
export const set = (values) => Object.assign(state, values);
export function run() {
	set({ h: undefined, k: null, v: 1, o: { x: F[0] } });
	instance = start(Scene, renderer);
}
export const unmount = () => svelte.unmount(instance);
export { check } from './renderer.js';
export { F };
