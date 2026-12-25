<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

<svelte:boundary>{let a = 1, b = $state(await o)}</svelte:boundary>
