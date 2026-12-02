<script>
	let a = $state(2);
	let b = $state(5);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([4, 1, 3]);
	let os = $state([{ id: 5, t: 'b' }]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { a = 1; s = 'x y'; f = false; xs = [1, 8, 7, 4]; os = [{ id: 5, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'b' }; },
		() => { a = 5; b = 2; xs = [7, 1, 8]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'x y' }]; o = { id: 5, t: 'q' }; tag = 'section'; },
		() => { xs = [1, 8, 7]; os = [{ id: 9, t: 'n' }]; o = null; tag = null; },
	];
	let step = 0;
</script>

<output><div>{#key f}{b + 3}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
