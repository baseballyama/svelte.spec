<svelte:options runes={true} />

<script>
	import { mount, unmount } from 'svelte';
	import { children, element, node } from './page.js';
	import C0 from './C0.svelte';

	const targets = [element(), element()];
	const apps = [];
	const order = [];

	// the second callback is registered last, so it is called first exactly if the promise is still pending
	function settle(i, promise) {
		promise.then((value) => order.push(`promise ${i}: ${value}`));
		Promise.resolve().then(() => order.push(`after ${i}`));
	}
	const steps = [
		() => targets[0].insertBefore(node(0), null),
		() => targets[1].insertBefore(node(1), null),
		() => targets[0].insertBefore(node(2), null),
		() => settle(0, unmount(apps[0], { outro: true })),
		() => (apps[0] = mount(C0, { target: targets[0], props: { at: '0:0', p0: 0 } })),
		() => node(1).remove(),
		() => apps[0].b1(),
		() => node(0).remove(),
		() => apps[0].a0(),
		() => node(2).remove(),
		() => apps[0].b0(),
		() => settle(1, unmount(apps[0])),
		() => apps[0].b1(),
		() => settle(2, unmount(apps[0], { outro: true }))
	];

	export const step = (i) => void steps[i]();
	export const show = (all) => targets.map((t, i) => children(t, all[i]));
	export const settled = () => order;
</script>
