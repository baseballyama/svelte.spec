<script>
	import { getAllContexts } from 'svelte';
	import { keep } from './run.js';
	import C11 from './C11.svelte';

	$effect(() => keep(10, getAllContexts()));
</script>

<C11 />
