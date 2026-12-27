<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	let d = 'd';
</script>

<Child let:o={{ a: a = d, b: b = 'no', c: { k: e = 2 } = { k: d } }} let:l={[f = 3, g = 'no', h = f, { m, n = [m, h] } = { m: g }]}>{a}|{b}|{e}|{f}|{g}|{h}|{m}|{n[0]}{n[1]}</Child><button onclick={() => { d = 'D' }}>x</button>
