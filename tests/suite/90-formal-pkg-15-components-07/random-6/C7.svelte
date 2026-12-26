<svelte:options runes={true} />

<script>
	import { getContext, hasContext, onDestroy } from 'svelte';
	import { deriveds, run, say } from './run.js';
	import { states } from './state.svelte.js';
	import { f8 } from './helpers.svelte.js';
	import C8 from './C8.svelte';

	let { children } = $props();
	f8();
	$effect(() => {
		states.now[0];
		run(24, () => getContext('c'));
	});
	run(26, () => onDestroy(() => {
		say(25);
	}));
</script>

<i {@attach () => {
	states.now[0];
	run(27, () => hasContext('b'));
	deriveds[0]?.();
}}></i>
{@render children?.()}
<C8 />
