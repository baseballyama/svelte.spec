<script>
	let a = $state(4);
	let b = $state(0);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([5]);
	let os = $state([{ id: 3, t: 'q' }, { id: 2, t: 'q' }, { id: 6, t: 'x y' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 8; b = 6; os = [{ id: 2, t: 'x y' }, { id: 4, t: 'x y' }]; o = { id: 6, t: 'b' }; },
		() => { b = 4; f = false; xs = [5, 7]; os = [{ id: 2, t: 'q' }, { id: 1, t: 'q' }, { id: 6, t: 'b' }, { id: 4, t: 'x y' }, { id: 3, t: 'x y' }]; o = null; },
	];
	let step = 0;
</script>

<output><div>{#key a % 2}y z{xs.length % 2 === 0}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
