<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{const a = await o}
{let b = $derived(1 + (await o))}
{const c = async () => await o}
