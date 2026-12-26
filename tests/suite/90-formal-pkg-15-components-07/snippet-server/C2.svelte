<svelte:options runes={true} />

<script>
	import { getAllContexts, getContext, setContext } from 'svelte';
	import { run, text } from './run.js';

	let { children } = $props();
	run(7, () => setContext('b', 'renderer'));
	run(8, () => getContext('a'));
</script>

{@render children?.()}
{text(() => {
	run(9, () => getAllContexts());
})}
