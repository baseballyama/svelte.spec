<svelte:options runes={true} />

<script>
	import { mount } from 'svelte';
	import { children, element, node } from './page.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';

	const targets = [element(), element()];
	const apps = [];
	const steps = [
		() => targets[0].insertBefore(node(0), null),
		() => targets[0].insertBefore(node(1), null),
		() => targets[0].insertBefore(node(2), null),
		() => (apps[0] = mount(C0, { target: targets[0], props: { at: '0:0' } })),
		() => targets[0].insertBefore(node(3), null),
		() => (apps[1] = mount(C0, { target: targets[0], props: { at: '1:0' } })),
		() => (apps[2] = mount(C1, { target: targets[1], props: { at: '2:0' } })),
		() => targets[0].insertBefore(node(4), null),
		() => apps[0].off0(),
		() => apps[1].off1(),
		() => apps[0].off1(),
		() => apps[0].on0()
	];

	export const step = (i) => void steps[i]();
	export const show = (all) => targets.map((t, i) => children(t, all[i]));
</script>
