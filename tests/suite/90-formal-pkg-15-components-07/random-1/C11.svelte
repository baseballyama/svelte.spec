<svelte:options runes={true} />

<script>
	import { hasContext } from 'svelte';
	import { deriveds, run, text } from './run.js';
	import { states } from './state.svelte.js';
	import { f8 } from './helpers.svelte.js';
	import C12 from './C12.svelte';

	let { children } = $props();
	f8();
	run(39, () => hasContext('a'));
</script>

<C12 />
{@render children?.()}
{text(() => {
	states.now[1];
	run(46, () => hasContext('b'));
	deriveds[1]?.();
})}
