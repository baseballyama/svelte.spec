<svelte:options runes={true} />

<script>
	import { hasContext, onMount, setContext } from 'svelte';
	import * as svelte from 'svelte';
	import { deriveds, run, say, text } from './run.js';
	import { states } from './state.svelte.js';
	import C3 from './C3.svelte';
	import C5 from './C5.svelte';

	let { children } = $props();
	run(6, () => setContext('b', 1));
	run(2, () => svelte.afterUpdate(() => {
		say(1);
	}));
	run(5, () => onMount(() => {
		run(3, () => hasContext('b'));
		deriveds[0]?.();
		return () => {
			say(4);
		};
	}));
</script>

{@render children?.()}
<C3>
	<C5 />
</C3>
{text(() => {
	states.now[1];
	run(7, () => hasContext('b'));
	deriveds[0]?.();
})}
