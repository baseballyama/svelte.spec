<script>
	let a = $state(1);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([6, 2, 3]);
	let os = $state([{ id: 4, t: 'x y' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { b = 6; s = 'q'; xs = [6, 7, 8]; os = [{ id: 4, t: 'a' }]; o = null; tag = 'svg'; },
		() => { a = 8; f = false; xs = [5, 4]; os = [{ id: 4, t: 'a' }, { id: 3, t: 'a' }, { id: 1, t: 'b' }, { id: 2, t: 'q' }, { id: 5, t: 'b' }]; },
		() => { a = 3; b = 3; s = 'x y'; xs = [5, 7]; os = [{ id: 2, t: 'b' }, { id: 1, t: 'cd' }, { id: 4, t: 'a' }, { id: 3, t: 'a' }]; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{s}</span>{/snippet}<div>{@render row(a % 3, s + '!')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
