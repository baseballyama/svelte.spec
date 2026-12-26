<svelte:options runes={true} />

<script>
	import { hasContext, setContext } from 'svelte';
	import { deriveds, run, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f10, f9 } from './helpers.svelte.js';

	let { children } = $props();
	run(31, () => setContext('b', 3));
	f9();
</script>

<i {@attach () => {
	states.now[0];
	run(32, () => hasContext('b'));
	deriveds[1]?.();
}}></i>
{@render children?.()}
{text(() => {
	states.now[1];
	f10();
})}
