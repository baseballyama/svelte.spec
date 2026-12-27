<svelte:options runes />

<script>
	import { hydrate, onDestroy, onMount } from 'svelte';
	import { called, get, host, map, opened, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f3 as F3, f9 as F9 } from './functions.svelte.js';
	let { p } = $props();
	$effect(() => {
		called('$effect', 4);
		say(3, p);
	});
	onDestroy(() => {
		called('onDestroy', 6);
		get(5, 'b');
	});
	onMount(() => {
		called('onMount', 26);
		opened(24, hydrate(F3, { target: host(24, true), props: { p: 8 }, context: map(24, []) }));
		say(25, vars[1]);
	});
	onDestroy(() => {
		called('onDestroy', 28);
		get(27, 'b');
	});
	export function x() {
		return 6;
	}
</script>

t29;<F9 p={vars[1]} bind:this={refs[53]} />
