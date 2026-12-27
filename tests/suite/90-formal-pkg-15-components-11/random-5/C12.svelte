<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { get } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('a', 49);
	get(33, 'b');
</script>

{p};t34;{p + vars[0]};
