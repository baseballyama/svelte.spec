<svelte:options runes />

<script>
	import { called, get } from './run.js';
	get(25, 'k');
	get(26, 'given');
	$effect(() => {
		called('$effect', 29);
		get(27, 'k');
		get(28, 'given');
	});
</script>

t30;
