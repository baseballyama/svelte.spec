<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{const q = 1}
{let w = $state(q)}{const n0 = w}
{let x = $state(() => 1)}{const n1 = x}
{let z = $state(1 + 1)}{const n2 = z}
{let { r } = $state.raw(o)}{const n3 = r}
