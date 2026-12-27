<svelte:options runes />

<script>
	import { onMount } from 'svelte';
	import { called, get, refs, say } from './run.js';
	import { f9 as F9 } from './functions.svelte.js';
	let { p } = $props();
	onMount(() => {
		called('onMount', 27);
		say(25, p);
		get(26, 'a');
	});
</script>

<F9 p={p} bind:this={refs[35]} />
