<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get, say } from './run.js';
	let { p } = $props();
	setContext('a', 51);
	get(22, 'b');
	$effect(() => {
		called('$effect', 24);
		get(23, 'a');
	});
	say(25, 8);
	get(26, 'a');
</script>

{p};t27;
