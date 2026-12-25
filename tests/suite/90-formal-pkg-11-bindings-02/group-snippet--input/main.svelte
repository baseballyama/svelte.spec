<script>
	let v = $state('a'), w = $state('b');
	let el = $state(), f = (x) => x;
	let o = $state({ a: 'a', b: { c: 'c' } });
	const k = { a: 'a' };
</script>

{#snippet s(p)}<input type="radio" value="a" bind:group={p.a} />{/snippet}
