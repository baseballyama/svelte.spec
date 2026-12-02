<script>
	let a = $state(2);
	let b = $state(1);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([{ id: 2, t: 'b' }, { id: 4, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { s = 'q'; f = true; xs = [3, 6]; os = [{ id: 2, t: 'b' }, { id: 4, t: 'a' }]; tag = 'svg'; },
		() => { a = 9; b = 4; s = 'x y'; f = false; },
		() => { b = 3; xs = [6, 3]; os = [{ id: 2, t: 'b' }]; },
		() => { a = 0; xs = [2, 4, 3]; os = [{ id: 4, t: 'cd' }, { id: 3, t: 'b' }, { id: 6, t: 'cd' }, { id: 5, t: 'x y' }, { id: 1, t: 'q' }]; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(xs.length, s + '!')}</div><div>{@render row(b * 2, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
