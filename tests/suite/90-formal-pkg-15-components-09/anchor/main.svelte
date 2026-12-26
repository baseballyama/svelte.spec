<svelte:options runes={true} />

<script>
	import { mount } from 'svelte';
	import { at, children, element, node } from './page.js';
	import C0 from './C0.svelte';
	import C1 from './C1.svelte';

	const targets = [element()];
	const apps = [];
	const steps = [
		() => targets[0].insertBefore(node(0), null),
		() => targets[0].insertBefore(node(1), null),
		() => targets[0].insertBefore(node(2), null),
		() => (apps[0] = mount(C0, { target: targets[0], anchor: node(0), props: { at: '0:0' } })),
		() => (apps[1] = mount(C1, { target: targets[0], anchor: node(1), props: { at: '1:0' } })),
		() => (apps[2] = mount(C0, { target: targets[0], anchor: node(2), props: { at: '2:0' } })),
		() => (apps[3] = mount(C1, { target: targets[0], anchor: at(targets[0], '1:0.1'), props: { at: '3:0' } })),
		() => (apps[4] = mount(C0, { target: targets[0], anchor: at(targets[0], '0:0'), props: { at: '4:0' } })),
		() => apps[1].off0(),
		() => apps[3].off1(),
		() => apps[1].on0(),
		() => apps[3].off0()
	];

	export const step = (i) => void steps[i]();
	export const show = (all) => targets.map((t, i) => children(t, all[i]));
</script>
