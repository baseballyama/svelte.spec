<script>
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

{#each [1] as item, i (item)}<input bind:value={i} />{/each}
