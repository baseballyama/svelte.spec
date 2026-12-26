<svelte:options runes={true} />

<script>
	import { setContext } from 'svelte';
	import { run } from './run.js';

	let { children } = $props();
	run(3, () => setContext('b', 2));
	run(4, () => setContext('c', 2));
</script>

{@render children?.()}
