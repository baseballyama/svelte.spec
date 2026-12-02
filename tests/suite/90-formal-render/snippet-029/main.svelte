<script>
	let a = $state(5);
	let b = $state(7);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'b' }, { id: 6, t: 'cd' }]);
	let o = $state({ id: 5, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { a = 9; f = true; os = [{ id: 3, t: 'b' }, { id: 9, t: 'n' }]; },
		() => { b = 1; xs = [6, 4]; o = { id: 7, t: 'q' }; },
		() => { xs = [6, 8, 7]; os = [{ id: 3, t: 'b' }]; o = { id: 3, t: 'a' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{xs.length > 4 ? 'big' : 'small'}</span>{/snippet}<div>{@render row(b % 3, xs.length > 4 ? 'big' : 'small')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
