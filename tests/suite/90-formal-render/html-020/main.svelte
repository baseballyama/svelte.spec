<script>
	let a = $state(3);
	let b = $state(9);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'q' }, { id: 6, t: 'b' }, { id: 2, t: 'x y' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('b');
	const steps = [
		() => { b = 6; xs = [1, 4, 2, 3]; os = [{ id: 1, t: 'q' }]; },
		() => { b = 7; s = 'b'; f = true; xs = [7, 1, 4, 8]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>{@html f ? null : s}</div></output>
<button onclick={() => steps[step++]()}>next</button>
