<svelte:options runes />

<script>
	import { hydrate, mount, onMount, setContext } from 'svelte';
	import { called, host, map, opened, refs } from './run.js';
	import { vars } from './state.svelte.js';
	import { f10 as F10, f19 as F19, f27 as F27, f3 as F3, f7 as F7 } from './functions.svelte.js';
	let { p } = $props();
	setContext('b', 37);
	setContext('a', 63);
	onMount(() => {
		called('onMount', 13);
		opened(12, mount(F3, { target: host(12), props: { p: 1 }, context: map(12, [['a', 84]]) }));
	});
	$effect(() => {
		called('$effect', 65);
		opened(27, hydrate(F7, { target: host(27, true), props: { p: 2 }, context: map(27, []) }));
		opened(64, mount(F10, { target: host(64), props: { p: 2 }, context: map(64, [['a', 33], ['a', 61]]) }));
	});
	export function x() {
		return 6;
	}
</script>

<div><F19 p={p + vars[0]} /></div><F27 p={7} bind:this={refs[102]} />
