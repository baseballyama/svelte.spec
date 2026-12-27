<svelte:options runes />

<script>
	import { onDestroy, onMount, setContext } from 'svelte';
	import { called, get } from './run.js';
	import { vars } from './state.svelte.js';
	setContext('w3', 31);
	onMount(() => {
		called('onMount', 35);
		get(34, 'b');
	});
	onMount(() => {
		called('onMount', 37);
		get(36, 'w3');
	});
	onDestroy(() => {
		called('onDestroy', 40);
		get(38, 'b');
		get(39, 'b');
	});
	get(41, 'w3');
</script>

{vars[1]};
