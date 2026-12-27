<svelte:options runes />

<script>
	import { all, called } from './run.js';
	all(11);
	$effect(() => {
		called('$effect', 13);
		all(12);
	});
</script>
