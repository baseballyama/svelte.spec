import { mount, unmount } from 'svelte';
import Child from './Child.svelte';

let s0 = $state(0);
const object = { get a() { return s0 > 0 ? s0 : undefined; }, get b() { return s0 > 0 ? s0 : undefined; } };

export const ops = {
	p4: () => { s0 = 0; },
	p6: () => { s0 = -1; },
	p10: () => { s0 = 2; },
	p12: () => { s0 = -2; },
};

/** @param {Element} target */
export function start(target) {
	const stop = $effect.root(() => {
	});
	const child = mount(Child, { target, props: object });
	return { child, stop: () => (stop(), unmount(child)) };
}
