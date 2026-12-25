<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{const c = async () => await o}
{const d = { async m() { return [await o]; } }}
{let e = $derived.by(async () => await o)}
