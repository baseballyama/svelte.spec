<svelte:options runes={true} />

<script>
	import { getContext, setContext } from 'svelte';
	import { run, text } from './run.js';
	import C2 from './C2.svelte';

	let { children } = $props();
	run(5, () => setContext('a', 'middle'));
	run(6, () => setContext('c', 'middle'));
</script>

<C2>
	{@render children?.()}
	{text(() => {
		run(10, () => getContext('b'));
	})}
</C2>
