<svelte:options runes={true} />

<script>
	import { getContext, setContext } from 'svelte';
	import { run, text } from './run.js';
	import { states } from './state.svelte.js';

	let { children } = $props();
	run(4, () => setContext('a', 'renderer'));
	run(5, () => setContext('c', 'renderer'));
	run(6, () => getContext('b'));
</script>

{@render children?.()}
{text(() => {
	states.now[0];
	run(7, () => getContext('a'));
})}
