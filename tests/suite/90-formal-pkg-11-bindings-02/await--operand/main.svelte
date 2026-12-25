<script>
	let v = $state('a'), w = $state('b');
	let el = $state(), f = (x) => x;
	let o = $state({ a: 'a', b: { c: 'c' } });
	const k = { a: 'a' };
</script>

<p bind:this={() => el, await f((x) => (el = x))}></p>
