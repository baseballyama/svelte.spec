<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	import { f29 as F29 } from './functions.svelte.js';
	let { p } = $props();
	setContext('w90', 41);
	setContext('a', 48);
	onDestroy(() => {
		called('onDestroy', 93);
		get(91, 'a');
		get(92, 'b');
	});
</script>

<F29 p={vars[0]} />{p + vars[0]};t101;
