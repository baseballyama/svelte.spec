<script>
	let a = $state(2);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([1, 3, 4, 2]);
	let os = $state([{ id: 1, t: 'x y' }, { id: 4, t: 'cd' }]);
	let o = $state({ id: 8, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { f = false; xs = [3, 1]; os = [{ id: 1, t: 'x y' }, { id: 5, t: 'q' }]; },
		() => { b = 2; f = true; xs = [3, 8, 7]; os = [{ id: 1, t: 'x y' }, { id: 5, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'x y' }; tag = null; },
		() => { a = 7; b = 7; s = 'b'; f = false; xs = [7, 3, 8]; o = { id: 2, t: 'cd' }; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(xs.length, s + '!')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
