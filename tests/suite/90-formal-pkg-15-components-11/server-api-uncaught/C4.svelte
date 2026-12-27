<svelte:options runes />

<script>
	import { onDestroy } from 'svelte';
	import { called, say } from './run.js';
	import C5 from './C5.svelte';
	import C7 from './C7.svelte';
	onDestroy(() => {
		called('onDestroy', 8);
		say(7, 3);
	});
</script>

<C5 p={0} /><C7 p={0} />
