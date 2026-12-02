<script>
	let a = $state(7);
	let b = $state(8);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'b' }]);
	let o = $state({ id: 2, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { a = 2; f = true; xs = [6]; os = [{ id: 1, t: 'q' }]; o = { id: 2, t: 'x y' }; },
		() => { b = 6; s = 'x y'; xs = []; o = null; },
	];
	let step = 0;
</script>

<output><div>{#key a}<div><em>e</em>{'m n'}</div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
