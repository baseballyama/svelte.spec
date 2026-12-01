<script>
	let n = $state(1);
	let obj = $state({ v: 'a' });
</script>

{#snippet s(x, { v })}<p>{x}</p><span>{v}</span>{/snippet}

<button onclick={() => { n++; obj = { v: 'b' }; }}>inc</button>
{@render s(n * 10, obj)}
