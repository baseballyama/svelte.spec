<svelte:options runes={true} />

<script>
	import { getAllContexts, hasContext, setContext } from 'svelte';
	import { deriveds, run } from './run.js';
	import { f5 } from './helpers.svelte.js';

	let { children } = $props();
	run(18, () => setContext('c', 1));
	f5();
	$effect(() => {
		run(17, () => getAllContexts());
		deriveds[0]?.();
	});
</script>

<i {@attach () => {
	run(19, () => hasContext('a'));
	deriveds[1]?.();
}}></i>
{@render children?.()}
