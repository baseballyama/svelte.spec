<svelte:options runes />

<script>
	import { setContext } from 'svelte';
	import { called, get } from './run.js';
	setContext('a', 23);
	$effect(() => {
		called('$effect', 18);
		get(17, 'w7');
	});
	get(19, 'w7');
	get(20, 'w7');
</script>

t21;t22;
