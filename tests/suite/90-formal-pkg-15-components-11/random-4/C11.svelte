<svelte:options runes />

<script>
	import { onDestroy, setContext } from 'svelte';
	import { called, get } from './run.js';
	setContext('b', 32);
	onDestroy(() => {
		called('onDestroy', 37);
		get(36, 'b');
	});
</script>

{2};
