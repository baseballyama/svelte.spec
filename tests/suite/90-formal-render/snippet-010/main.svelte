<script>
	let a = $state(4);
	let b = $state(9);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([1]);
	let os = $state([{ id: 3, t: 'a' }, { id: 6, t: 'b' }, { id: 2, t: 'q' }, { id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { a = 1; b = 6; os = [{ id: 6, t: 'a' }]; },
		() => { b = 1; os = [{ id: 6, t: 'q' }]; tag = 'b'; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(xs.length, s)}</div><div>{@render row(a * 2, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
