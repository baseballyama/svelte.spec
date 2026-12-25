import { mount, unmount } from 'svelte';
import Child from './Child.svelte';

const props = $state({ a: 1 });

export const ops = {
	p0: () => { props.a = 2; },
	p2: () => { props.b = 3; },
	p4: () => { props.a = undefined; },
};

/** @param {Element} target */
export function start(target) {
	const child = mount(Child, { target, props: props });
	return { child, stop: () => unmount(child) };
}
