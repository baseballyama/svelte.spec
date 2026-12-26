<svelte:options runes={true} />

<script>
	import { mount, unmount } from 'svelte';
	import { at, children, element, node } from './page.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';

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
		() => (apps[0] = mount(C0, { target: targets[0], props: { at: '0:0' } })),
		() => targets[0].insertBefore(node(3), null),
		() => (apps[1] = mount(C2, { target: targets[0], anchor: at(targets[0], '0:0.1'), props: { at: '1:0' } })),
		() => (apps[2] = mount(C1, { target: targets[1], props: { at: '2:0' } })),
		() => settle(0, unmount(apps[1])),
		() => (apps[3] = mount(C2, { target: targets[0], anchor: at(targets[0], '0:0'), props: { at: '3:0' } })),
		() => settle(1, unmount(apps[0])),
		() => apps[2].off0(),
		() => settle(2, unmount(apps[2])),
		() => settle(3, unmount(apps[3]))
	];

	export const step = (i) => void steps[i]();
	export const show = (all) => targets.map((t, i) => children(t, all[i]));
	export const settled = () => order;
</script>
