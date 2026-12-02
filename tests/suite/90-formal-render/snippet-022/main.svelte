<script>
	let a = $state(9);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([3]);
	let os = $state([{ id: 5, t: 'x y' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 1; s = 'x y'; f = true; tag = 'section'; },
		() => { b = 4; xs = [1, 6]; os = [{ id: 3, t: 'q' }]; o = { id: 1, t: 'b' }; tag = null; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{!f}</span>{/snippet}<div>{@render row(b * 2, b + 2 > 4 ? 'big' : 'small')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
