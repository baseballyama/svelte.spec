<svelte:options runes={true} />

<script>
	import { mount, unmount } from 'svelte';
	import { children, describe, element, objects } from './page.js';
	import C0 from './C0.svelte';

	const targets = [element()];
	const apps = [];
	const order = [];

	// the second callback is registered last, so it is called first exactly if the promise is still pending
	function settle(i, promise) {
		promise.then((value) => order.push(`promise ${i}: ${value}`));
		Promise.resolve().then(() => order.push(`after ${i}`));
	}
	const steps = [
		() => (apps[0] = mount(C0, { target: targets[0], props: { at: '0:0', p0: 3 } })),
		() => (apps[1] = mount(C0, { target: targets[0], props: { at: '1:0', p0: 4 } })),
		() => console.log([apps[0], apps[1], objects.get('0:0.1'), objects.get('1:0.2')].map(describe).join('; ')),
		() => console.log(`constant ${apps[0].answer}`),
		() => apps[0].show(),
		() => apps[1].show(),
		() => apps[1].hide(),
		() => apps[0].show(),
		() => objects.get('0:0.2').set(),
		() => settle(0, unmount(apps[0])),
		() => apps[0].hide(),
		() => apps[0].show(),
		() => apps[1].show()
	];

	export const step = (i) => void steps[i]();
	export const show = (all) => targets.map((t, i) => children(t, all[i]));
	export const settled = () => order;
</script>
