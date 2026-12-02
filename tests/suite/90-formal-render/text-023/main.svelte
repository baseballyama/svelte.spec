<script>
	let a = $state(6);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([1, 4]);
	let os = $state([{ id: 6, t: 'x y' }]);
	let o = $state({ id: 9, t: 'b' });
	let tag = $state(null);
	const steps = [
		() => { a = 0; s = 'q'; xs = [1, 7]; os = [{ id: 6, t: 'x y' }, { id: 9, t: 'n' }]; },
		() => { b = 7; s = 'cd'; xs = [7, 1]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }]; o = null; },
	];
	let step = 0;
</script>

<output><span>n: {f} / {a}</span><div>{a % 3 > 4 ? 'big' : 'small'} / {!f}</div>{f ? null : a}</output>
<button onclick={() => steps[step++]()}>next</button>
