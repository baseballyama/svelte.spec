<svelte:options runes />

<script>
	import { onMount } from 'svelte';
	import { called, get } from './run.js';
	get(13, 'a');
	get(14, 'b');
	get(15, 'c');
	onMount(() => {
		called('onMount', 19);
		get(16, 'a');
		get(17, 'b');
		get(18, 'c');
	});
</script>
