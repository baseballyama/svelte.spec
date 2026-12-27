<svelte:options runes />

<script>
	import { onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { f13 as F13 } from './functions.svelte.js';
	let { p } = $props();
	setContext('a', 43);
	$effect(() => {
		called('$effect', 36);
		say(35, p);
	});
	onMount(() => {
		called('onMount', 39);
		get(37, 'a');
		get(38, 'w34');
	});
</script>

<F13 p={3} />
