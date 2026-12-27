<svelte:options runes />

<script>
	import { hydrate, onDestroy } from 'svelte';
	import { called, caught, get, host, opened } from './run.js';
	import { vars } from './state.svelte.js';
	import { f26 as F26 } from './functions.svelte.js';
	import C25 from './C25.svelte';
	$effect(() => {
		called('$effect', 84);
		get(81, 'a');
		caught(83, () => opened(83, hydrate(C25, { target: host(83, true), props: { p: 0 } })));
	});
	onDestroy(() => {
		called('onDestroy', 86);
		get(85, 'a');
	});
</script>

<div><F26 p={vars[1]} /></div>
