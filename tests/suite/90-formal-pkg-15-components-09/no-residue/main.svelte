<svelte:options runes={true} />

<script>
	import { mount, unmount } from 'svelte';
	import { children, element, node } from './page.js';
	import C0 from './C0.svelte';
	import C2 from './C2.svelte';

	const targets = [element()];
	const apps = [];
	const order = [];

	// the second callback is registered last, so it is called first exactly if the promise is still pending
	function settle(i, promise) {
		promise.then((value) => order.push(`promise ${i}: ${value}`));
		Promise.resolve().then(() => order.push(`after ${i}`));
	}
	const steps = [
		() => targets[0].insertBefore(node(0), null),
		() => targets[0].insertBefore(node(1), null),
		() => (apps[0] = mount(C0, { target: targets[0], props: { at: '0:0' } })),
		() => (apps[1] = mount(C0, { target: targets[0], anchor: node(1), props: { at: '1:0' } })),
		() => targets[0].insertBefore(node(2), null),
		() => (apps[2] = mount(C0, { target: targets[0], props: { at: '2:0' } })),
		() => apps[0].off0(),
		() => apps[1].off1(),
		() => apps[2].off0(),
		() => node(0).remove(),
		() => targets[0].insertBefore(node(3), node(1)),
		() => settle(0, unmount(apps[1])),
		() => apps[0].on0(),
		() => settle(1, unmount(apps[0])),
		() => settle(2, unmount(apps[2])),
		() => (apps[3] = mount(C2, { target: targets[0], props: { at: '3:0' } })),
		() => settle(3, unmount(apps[3])),
		() => (apps[4] = mount(C2, { target: targets[0], anchor: node(3), props: { at: '4:0' } })),
		() => settle(4, unmount(apps[4]))
	];

	export const step = (i) => void steps[i]();
	export const show = (all) => targets.map((t, i) => children(t, all[i]));
	export const settled = () => order;
</script>
