<svelte:options runes={true} />

<script>
	import Child from './Child.svelte';
	let o = $state('parent');
</script>

<Child let:o={{ a, b: c, d: { e, f: [g, h] }, none, ...r }} let:l={[i, { a: j }]} let:s={t}>{a}|{c}|{e}|{g}|{h}|{none}|{r.x}{r.a}|{i}|{j}|{t}|{o}</Child>
