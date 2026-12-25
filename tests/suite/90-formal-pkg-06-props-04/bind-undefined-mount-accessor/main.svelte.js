import { mount, unmount } from 'svelte';
import Child from './Child.svelte';

let s0 = $state();

export const ops = {

};

/** @param {Element} target */
export function start(target) {
	const child = mount(Child, { target, props: { get a() { return s0; }, set a(v) { s0 = v; } } });
	return { child, stop: () => unmount(child) };
}
