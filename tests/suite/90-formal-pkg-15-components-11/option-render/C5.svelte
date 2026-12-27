<svelte:options runes />

<script>
	import { called, get } from './run.js';
	get(14, 'k');
	get(15, 'given');
	$effect(() => {
		called('$effect', 18);
		get(16, 'k');
		get(17, 'given');
	});
</script>

t19;
