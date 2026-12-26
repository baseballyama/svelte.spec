<svelte:options runes={true} />

<script>
	import { mount, unmount } from 'svelte';
	import { children, element, objects } from './page.js';
	import C0 from './C0.svelte';
	import C2 from './C2.svelte';

	const targets = [element()];
	const apps = [];
	const plain = [];
	const order = [];

	// the second callback is registered last, so it is called first exactly if the promise is still pending
	function settle(i, promise) {
		promise.then((value) => order.push(`promise ${i}: ${value}`));
		Promise.resolve().then(() => order.push(`after ${i}`));
	}
	const steps = [
		() => (apps[0] = mount(C0, { target: targets[0], props: { at: '0:0' } })),
		() => (apps[1] = mount(C2, { target: targets[0], props: { at: '1:0' } })),
		() => (plain[0] = {}),
		() => settle(0, unmount(objects.get('0:0.1'))),
		() => settle(1, unmount(plain[0])),
		() => settle(2, unmount(undefined)),
		() => settle(3, unmount(apps[0])),
		() => settle(4, unmount(apps[0])),
		() => settle(5, unmount(apps[0], { outro: true })),
		() => settle(6, unmount(objects.get('0:0.0'))),
		() => settle(7, unmount(apps[1], { outro: true })),
		() => settle(8, unmount(apps[1])),
		() => settle(9, unmount(apps[1], { outro: true })),
		() => settle(10, unmount(apps[1]))
	];

	export const step = (i) => void steps[i]();
	export const show = (all) => targets.map((t, i) => children(t, all[i]));
	export const settled = () => order;
</script>
