import * as svelte from 'svelte';
import Scene from './Scene.svelte';
import { state } from './state.svelte.js';
import { start } from './renderer.js';
import { F } from './functions.js';
import renderer from './a.js';

let instance;
export const set = (values) => Object.assign(state, values);
export function run() {
	set({ h: F[0], k: F[1], o: { onclick: F[0], onclickcapture: F[1], onClick: F[2], onFooCapture: F[0], onfoocapture: F[1], ongotpointercapture: F[2], ongotpointercapturecapture: F[0], onlostpointercapture: F[1], onlostpointercapturecapture: F[2], onGotpointercapture: F[0], on: F[1], oncapture: F[2], oncapturecapture: F[0], "onmy-event": F[1], ontouchstart: F[2], ontouchmovecapture: F[0], onpointerdown: F[1], onload: F[2], Onfoo: F[3], ONfoo: F[3], oN1: F[3], $$onx: F[3] }, w: { onclick: F[2], On: 1 } });
	instance = start(Scene, renderer);
}
export const unmount = () => svelte.unmount(instance);
export { check } from './renderer.js';
export { F };
