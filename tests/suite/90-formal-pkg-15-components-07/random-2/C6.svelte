<svelte:options runes={true} />

<script>
	import { hasContext, onDestroy } from 'svelte';
	import { deriveds, run, say, text } from './run.js';
	import { states } from './state.svelte.js';
	import C7 from './C7.svelte';

	let { children } = $props();
	run(19, () => onDestroy(() => {
		say(18);
	}));
	run(21, () => onDestroy(() => {
		say(20);
	}));
	$effect(() => {
		states.now[0];
		run(22, () => hasContext('a'));
		deriveds[0]?.();
	});
</script>

<C7>
	{text(() => {
		states.now[0];
		run(28, () => hasContext('c'));
	})}
</C7>
{@render children?.()}
{text(() => {
	states.now[0];
	run(29, () => hasContext('b'));
})}
