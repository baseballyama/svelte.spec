<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{let a = $derived(1 + (await o))}
