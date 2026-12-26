<svelte:options customRenderer="./z.js" />
<script>
	import { setContext } from 'svelte';
	let { go, entries } = $props();
	for (const [key, value] of entries) setContext(key, value);
	go();
</script>
<outer>outer</outer>
