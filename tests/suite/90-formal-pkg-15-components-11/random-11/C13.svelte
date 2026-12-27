<svelte:options runes />

<script>
	import { hydrate, onDestroy, onMount, setContext } from 'svelte';
	import { called, get, host, map, opened } from './run.js';
	import { vars } from './state.svelte.js';
	import C14 from './C14.svelte';
	import C15 from './C15.svelte';
	let { p } = $props();
	setContext('w3', 59);
	onMount(() => {
		called('onMount', 61);
		opened(60, hydrate(C14, { target: host(60, true), props: { p: 0 }, context: map(60, [['w3', 80]]) }));
	});
	onDestroy(() => {
		called('onDestroy', 64);
		get(62, 'w57');
		get(63, 'a');
	});
</script>

t65;{p + vars[0]};<div><C15 p={7} /></div>
