<svelte:options runes />

<script>
	import { called, get } from './run.js';
	get(34, 'k');
	get(35, 'given');
	$effect(() => {
		called('$effect', 38);
		get(36, 'k');
		get(37, 'given');
	});
</script>

t39;
