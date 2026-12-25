<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{const a = async () => { let d = $derived(await o); return d; }}
