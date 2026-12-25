import { mount, unmount } from 'svelte';
import Child from './Child.svelte';

let s0 = $state(1);
let s1 = $state();

export const ops = {
	p1: () => { s0 = 2; },
	p3: () => { s1 = 3; },
};

/** @param {Element} target */
export function start(target) {
	const child = mount(Child, { target, props: { get a() { return s0; }, set a(v) { s0 = v; }, get b() { return s1; } } });
	return { child, stop: () => unmount(child) };
}
