<script>
	import { getAllContexts } from 'svelte';
	import { keep } from './run.js';
	import C6 from './C6.svelte';

	$effect(() => keep(5, getAllContexts()));
</script>

<C6 />
