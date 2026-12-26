<svelte:options runes={true} />

<script>
	import { hasContext } from 'svelte';
	import { run, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f6 } from './helpers.svelte.js';

	let { children } = $props();
	f6();
</script>

{@render children?.()}
{text(() => {
	states.now[0];
	run(34, () => hasContext('c'));
})}
