<svelte:options runes />

<script>
	import { hydrate, onMount } from 'svelte';
	import { called, host, map, opened, refs, say } from './run.js';
	import { vars } from './state.svelte.js';
	import { f6 as F6 } from './functions.svelte.js';
	import C8 from './C8.svelte';
	let { p } = $props();
	onMount(() => {
		called('onMount', 14);
		opened(12, hydrate(F6, { target: host(12, true), props: { p: 4 }, context: map(12, [['b', 0]]) }));
		say(13, p);
	});
	$effect(() => {
		called('$effect', 16);
		say(15, p);
	});
	export function x() {
		return vars[1];
	}
</script>

<C8 p={p + vars[0]} bind:this={refs[20]} />
