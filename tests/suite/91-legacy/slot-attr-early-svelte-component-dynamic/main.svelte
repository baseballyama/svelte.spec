<script>
	import C from './C.svelte';
	let n = 'a';
</script>

<svelte:component this={C}><p slot={n}>a</p></svelte:component>
