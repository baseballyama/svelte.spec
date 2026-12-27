<svelte:options runes />

<script>
	import { called, get } from './run.js';
	import C6 from './C6.svelte';
	get(6, 'a');
	get(7, 'b');
	get(8, 'c');
	$effect(() => {
		called('$effect', 12);
		get(9, 'a');
		get(10, 'b');
		get(11, 'c');
	});
</script>

<C6 p={0} />
