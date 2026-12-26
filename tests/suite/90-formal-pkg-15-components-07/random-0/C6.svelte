<svelte:options runes={true} />

<script>
	import { hasContext, setContext } from 'svelte';
	import { run } from './run.js';
	import { states } from './state.svelte.js';
	import { f8, f9 } from './helpers.svelte.js';

	let { children } = $props();
	run(24, () => setContext('a', 3));
	f8();
	run(28, () => hasContext('b'));
</script>

{@render children?.()}
{@render children?.()}
<i {@attach () => {
	states.now[1];
	f9();
}}></i>
