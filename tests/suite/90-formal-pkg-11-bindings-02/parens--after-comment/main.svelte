<script>
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

<p bind:this={/* a ( b */ (() => el, (x) => (el = x))}></p>
