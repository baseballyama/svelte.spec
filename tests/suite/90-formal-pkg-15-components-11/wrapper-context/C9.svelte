<svelte:options runes />

<script>
	import { onMount } from 'svelte';
	import { called, get } from './run.js';
	get(27, 'a');
	get(28, 'b');
	get(29, 'c');
	onMount(() => {
		called('onMount', 33);
		get(30, 'a');
		get(31, 'b');
		get(32, 'c');
	});
</script>
