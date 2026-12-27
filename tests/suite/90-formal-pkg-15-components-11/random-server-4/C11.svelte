<svelte:options runes />

<script>
	import { onMount } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	onMount(() => {
		called('onMount', 29);
		get(28, 'a');
	});
	onMount(() => {
		called('onMount', 31);
		get(30, 'a');
	});
	say(32, p + vars[1]);
	get(33, 'a');
</script>

t34;t35;
