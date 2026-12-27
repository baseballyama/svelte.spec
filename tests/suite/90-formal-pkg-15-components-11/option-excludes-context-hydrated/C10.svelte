<svelte:options runes />

<script>
	import { called, get } from './run.js';
	get(36, 'k');
	get(37, 'given');
	$effect(() => {
		called('$effect', 40);
		get(38, 'k');
		get(39, 'given');
	});
</script>

t41;
