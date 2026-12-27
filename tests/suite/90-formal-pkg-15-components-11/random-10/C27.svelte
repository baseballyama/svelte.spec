<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get } from './run.js';
	let { p } = $props();
	setContext('w65', 7);
	onMount(() => {
		called('onMount', 87);
		get(86, 'a');
	});
</script>

{p};t88;
