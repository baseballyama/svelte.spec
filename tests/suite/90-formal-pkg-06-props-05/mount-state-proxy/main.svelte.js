import { mount, unmount } from 'svelte';
import Child from './Child.svelte';

const props = $state({ a: 1, c: 3 });
const object = props;

export const ops = {
	p1: () => props.a,
	p4: () => 'b' in props,
	p6: () => props.c,
	p7: () => { props.b = 8; },
	p11: () => props.b,
	p12: () => { props.c = 4; },
};

/** @param {Element} target */
export function start(target) {
	const stop = $effect.root(() => {
		$effect(() => { const v0 = props.a; console.log({ effect: 3, value: v0 }); });
		$effect(() => { const v0 = props.c; console.log({ effect: 4, value: v0 }); });
	});
	const child = mount(Child, { target, props: object });
	return { child, stop: () => (stop(), unmount(child)) };
}
