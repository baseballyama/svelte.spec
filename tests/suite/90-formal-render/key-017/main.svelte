<script>
	let a = $state(5);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([4, 2, 1, 3]);
	let os = $state([{ id: 1, t: 'q' }, { id: 2, t: 'x y' }, { id: 5, t: 'b' }, { id: 6, t: 'q' }, { id: 3, t: 'a' }]);
	let o = $state({ id: 1, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { b = 5; xs = [4, 7]; os = [{ id: 1, t: 'q' }]; o = { id: 6, t: 'x y' }; tag = 'section'; },
		() => { b = 7; s = 'q'; f = false; o = null; },
	];
	let step = 0;
</script>

<output><div>{#key s}w{'z'}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
