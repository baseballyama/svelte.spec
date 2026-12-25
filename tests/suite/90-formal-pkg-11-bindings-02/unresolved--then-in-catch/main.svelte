<script>
	let v = 'a', w = 'b';
	let el, f = (x) => x;
	let o = { a: 'a', b: { c: 'c' } };
	const k = { a: 'a' };
</script>

{#await f(1) then r}{r}{:catch e}{e}<input bind:value={r} />{/await}
