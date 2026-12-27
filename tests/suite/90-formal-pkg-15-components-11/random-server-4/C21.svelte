<svelte:options runes />

<script>
	import { hydrate, onDestroy } from 'svelte';
	import { called, caught, get, host, opened } from './run.js';
	import { vars } from './state.svelte.js';
	import C22 from './C22.svelte';
	let { p } = $props();
	onDestroy(() => {
		called('onDestroy', 65);
		caught(63, () => opened(63, hydrate(C22, { target: host(63, true), props: { p: 0 } })));
		get(64, 'a');
	});
</script>

t66;{p + vars[0]};
