<script>
	import C from './C.svelte';
	let o = { s: 1 }, y = 1;
</script>

{let v = $state.raw(1)}
{const { [v]: n0 } = {}}
{const n1 = class { a = v; }}
{const n2 = class { static a = v; }}
{const n3 = class { [v] = 1; }}
{const n4 = `${v}`}
{const n5 = v ? 1 : 2}
{const n6 = (v.x = 1)}
{const n7 = $inspect(1).with(v)}
{const n8 = $state.raw(v)}
{const n9 = $state({ a: v })}
{const n10 = { v }}
{const n11 = o[v]}
{const n12 = $derived(v), m12 = v}
