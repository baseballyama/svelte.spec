<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{let w = $state()}{const n0 = w}
{let x = $state([1])}{const n1 = x}
{let z = $state(o.f())}{const n2 = z}
{let { r } = $state({ r: 1 })}{const n3 = r}
{const s = 1}{const n4 = s}
{const t = $state.snapshot(o)}{const n5 = t}
