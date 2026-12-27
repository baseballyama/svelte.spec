<svelte:options runes />

<script>
	import { called, get } from './run.js';
	import C9 from './C9.svelte';
	get(20, 'a');
	get(21, 'b');
	get(22, 'c');
	$effect(() => {
		called('$effect', 26);
		get(23, 'a');
		get(24, 'b');
		get(25, 'c');
	});
</script>

<C9 p={0} />
