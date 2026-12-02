<script>
	let a = $state(4);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([6, 5]);
	let os = $state([{ id: 6, t: 'b' }]);
	let o = $state({ id: 1, t: 'x y' });
	let tag = $state('div');
	const steps = [
		() => { a = 1; tag = 'section'; },
		() => { b = 9; f = false; xs = [7, 6, 5]; os = [{ id: 6, t: 'b' }, { id: 9, t: 'n' }]; o = null; },
		() => { a = 2; b = 7; s = 'q'; xs = [7, 8, 5, 6]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'cd' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{f}</span>{/snippet}<div>{@render row(b % 3, b + 3 > 4 ? 'big' : 'small')}</div><div>{@render row(a * 2, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
