<script>
	import { getAllContexts } from 'svelte';
	import { keep } from './run.js';
	import C7 from './C7.svelte';

	$effect(() => keep(6, getAllContexts()));
</script>

<C7 />
