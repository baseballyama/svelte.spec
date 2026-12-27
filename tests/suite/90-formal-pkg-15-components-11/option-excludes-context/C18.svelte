<svelte:options runes />

<script>
	import { called, get } from './run.js';
	get(45, 'k');
	get(46, 'given');
	$effect(() => {
		called('$effect', 49);
		get(47, 'k');
		get(48, 'given');
	});
</script>

t50;
