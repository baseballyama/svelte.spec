<svelte:options runes={true} />

<script>
	import { getContext, setContext } from 'svelte';
	import { act, run } from './run.js';
	import C8 from './C8.svelte';

	let { children } = $props();
	run(23, () => setContext('a', 2));
</script>

<i use:act={() => {
	run(24, () => getContext('c'));
}}></i>
{@render children?.()}
<C8 />
