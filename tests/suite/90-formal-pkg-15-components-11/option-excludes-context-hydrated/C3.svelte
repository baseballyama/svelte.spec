<svelte:options runes />

<script>
	import { called, get } from './run.js';
	get(4, 'k');
	get(5, 'given');
	$effect(() => {
		called('$effect', 8);
		get(6, 'k');
		get(7, 'given');
	});
</script>

t9;
