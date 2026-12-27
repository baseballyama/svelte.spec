<svelte:options runes />

<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { called, get, say } from './run.js';
	import { vars } from './state.svelte.js';
	let { p } = $props();
	setContext('w35', 87);
	setContext('b', 36);
	onMount(() => {
		called('onMount', 50);
		say(49, 2);
	});
	onDestroy(() => {
		called('onDestroy', 52);
		get(51, 'b');
	});
	onDestroy(() => {
		called('onDestroy', 55);
		say(53, p + vars[0]);
		get(54, 'a');
	});
	get(56, 'b');
</script>

t57;{0};
