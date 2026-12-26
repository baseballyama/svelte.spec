<svelte:options runes={true} />

<script>
	import { mount, unmount } from 'svelte';
	import { children, describe, element, objects } from './page.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';

	const targets = [element()];
	const apps = [];
	const order = [];

	// the second callback is registered last, so it is called first exactly if the promise is still pending
	function settle(i, promise) {
		promise.then((value) => order.push(`promise ${i}: ${value}`));
		Promise.resolve().then(() => order.push(`after ${i}`));
	}
	const steps = [
		() => (apps[0] = mount(C0, { target: targets[0], props: { at: '0:0' } })),
		() => (apps[1] = mount(C1, { target: targets[0], props: { at: '1:0' } })),
		() => (apps[2] = mount(C1, { target: targets[0], props: { at: '2:0' } })),
		() => console.log([apps[0], apps[1], apps[2], objects.get('0:0.0'), objects.get('0:0.1'), objects.get('0:0.2.0.0'), objects.get('0:0.2.0.1'), objects.get('0:0.0')].map(describe).join('; ')),
		() => apps[0].off(),
		() => apps[0].on(),
		() => console.log([objects.get('0:0.2.0.0'), objects.get('0:0.2.0.1'), objects.get('0:0.0'), apps[0], apps[1]].map(describe).join('; ')),
		() => settle(0, unmount(apps[1])),
		() => (apps[3] = mount(C1, { target: targets[0], props: { at: '3:0' } })),
		() => console.log([apps[1], apps[3]].map(describe).join('; '))
	];

	export const step = (i) => void steps[i]();
	export const show = (all) => targets.map((t, i) => children(t, all[i]));
	export const settled = () => order;
</script>
