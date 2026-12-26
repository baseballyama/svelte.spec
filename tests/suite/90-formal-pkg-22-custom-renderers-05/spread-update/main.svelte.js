import * as svelte from 'svelte';
import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import { F } from './functions.js';
import renderer from './a.js';

let instance;
export const set = (values) => Object.assign(state, values);
export function run() {
	set({ v: 1, o: { onping: F[0], onpingcapture: null, onpong: undefined }, w: { onping: undefined } });
	instance = start(Scene, renderer);
}
export const unmount = () => svelte.unmount(instance);
export { check } from './renderer.js';
export { F };
