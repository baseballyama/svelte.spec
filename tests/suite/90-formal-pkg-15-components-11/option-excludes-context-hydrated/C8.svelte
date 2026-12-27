<svelte:options runes />

<script>
	import { hydrate, onMount, setContext } from 'svelte';
	import { called, host, map, opened } from './run.js';
	import C9 from './C9.svelte';
	setContext('k', 'inner');
	onMount(() => {
		called('onMount', 43);
		opened(42, hydrate(C9, { target: host(42, true), props: { p: 0 }, context: map(42, [['given', 4]]) }));
	});
</script>
