<svelte:options runes />

<script>
	import { called, get } from './run.js';
	get(24, 'k');
	get(25, 'given');
	$effect(() => {
		called('$effect', 28);
		get(26, 'k');
		get(27, 'given');
	});
</script>

t29;
