<script>
	let a = $state(3);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([3, 5, 4, 2, 6]);
	let os = $state([{ id: 4, t: 'q' }, { id: 1, t: 'q' }, { id: 5, t: 'q' }, { id: 3, t: 'b' }, { id: 2, t: 'a' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 4; xs = [6, 3, 8, 4, 2, 7, 5]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }, { id: 4, t: 'cd' }]; tag = 'b'; },
		() => { os = [{ id: 1, t: 'q' }]; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(b * 2, a % 3 > 4 ? 'big' : 'small')}</div><div>{@render row(b + 2, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
