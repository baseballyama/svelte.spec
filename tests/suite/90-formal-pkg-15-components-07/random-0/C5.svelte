<svelte:options runes={true} />

<script>
	import { getAllContexts, setContext } from 'svelte';
	import { run, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f6, f7 } from './helpers.svelte.js';

	let { children } = $props();
	run(18, () => setContext('a', 2));
	f6();
</script>

<i {@attach () => {
	states.now[0];
	run(22, () => getAllContexts());
}}></i>
{@render children?.()}
{text(() => {
	states.now[0];
	f7();
})}
