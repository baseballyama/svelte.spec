<script>
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

<input type="checkbox" value="a" bind:group={() => v, (x) => (v = x)} />
