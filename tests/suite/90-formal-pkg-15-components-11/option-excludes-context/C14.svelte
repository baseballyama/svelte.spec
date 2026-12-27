<svelte:options runes />

<script>
	import { called, get } from './run.js';
	get(56, 'k');
	get(57, 'given');
	$effect(() => {
		called('$effect', 60);
		get(58, 'k');
		get(59, 'given');
	});
</script>

t61;
