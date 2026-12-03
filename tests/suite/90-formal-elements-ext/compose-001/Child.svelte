<svelte:options customElement={{ tag: 'ce-x-cp-001', shadow: { mode: 'closed' } }} />

<script>
	import { createEventDispatcher, onMount } from 'svelte';
	const dispatch = createEventDispatcher();
	let b;
	const names = ["default","a","b"];
	const root = () => b.getRootNode();
	const styleHost = () => (root() instanceof ShadowRoot ? root() : document.head);
	export function fire(t) {
		dispatch(t, 'c');
	}
	export function inside(t, bubbles, composed) {
		b.dispatchEvent(new CustomEvent(t, { bubbles, composed }));
	}
	export function info() {
		const r = root();
		const slotEls = r instanceof ShadowRoot ? [...r.querySelectorAll('slot')] : [...b.parentNode.querySelectorAll(':scope > slot')];
		const assigned = r instanceof ShadowRoot
			? names.map((n) => (n === 'default' ? r.querySelector('slot:not([name])') : r.querySelector('slot[name="' + n + '"]')).assignedNodes().length)
			: null;
		return { slots: Object.keys($$slots).sort(), assigned, slotElements: slotEls.length, styles: styleHost().querySelectorAll('style').length };
	}
	onMount(() => {
		(globalThis.__ceExtLog ??= []).push(styleHost().querySelectorAll('style').length);
	});
</script>

<b bind:this={b}>c</b>
<slot>fd</slot>
<slot name="a">fa</slot>
<slot name="b"></slot>

<style>
	b {
		color: red;
	}
</style>
