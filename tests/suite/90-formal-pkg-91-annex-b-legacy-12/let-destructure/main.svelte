<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

<Child let:o={{ a, b: c, d: { e, f: [g, h] }, none, ...r }} let:l={[i, { a: j }, k]}>{a}|{c}|{e}|{g}|{h}|{none}|{r.x}{r.y}{r.a}{r.b}|{i}|{j}|{k}|</Child><Child let:o={{ 'b': b, "d": { 'e': s } }} let:l={[, { a: t }, , u]}>{b}|{s}|{t}|{u}</Child>
