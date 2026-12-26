import * as svelte from 'svelte';
import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import { F } from './functions.js';
import renderer from './a.js';

let instance;
export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: 1, h: F[0], k: F[1], o: { onpong: F[1] }, xs: [1, 2, 3] });
	instance = start(Scene, renderer);
}
export const unmount = () => svelte.unmount(instance);
export { check } from './renderer.js';
export { F };
