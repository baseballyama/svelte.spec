import { mount, unmount } from 'svelte';
import Child from './Child.svelte';

let s0 = $state(1);
let s1 = $state(0);
const object = {
	__proto__: {
		get b() { return s0; },
		set b(v0) { s0 = v0; const v2 = s1; s1 = v2 + 1; }
	},
	get a() { return s0; },
	set a(v0) { s0 = v0; const v2 = s1; s1 = v2 + 1; },
	get c() { return s0; }
};

export const ops = {
	p3: () => s1,
	p5: () => s1,
	p10: () => { s0 = 9; },
	p11: () => s1,
};

/** @param {Element} target */
export function start(target) {
	const stop = $effect.root(() => {
		$effect(() => { const v0 = s0; console.log({ effect: 3, value: v0 }); });
	});
	const child = mount(Child, { target, props: object });
	return { child, stop: () => (stop(), unmount(child)) };
}
