<script>
	let a = $state(3);
	let b = $state(3);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([1]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 3, t: 'x y' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 2, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { a = 2; b = 4; f = true; xs = [6, 4, 2, 5]; os = [{ id: 6, t: 'a' }]; o = null; },
		() => { a = 0; b = 6; s = 'x y'; xs = [4, 6, 2]; o = { id: 3, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div data-q="{xs.length > 4 ? 'big' : 'small'}" id="k">{'m n'}</div></output>
<button onclick={() => steps[step++]()}>next</button>
