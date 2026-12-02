<script>
	let a = $state(7);
	let b = $state(5);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([6, 1]);
	let os = $state([]);
	let o = $state({ id: 6, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { a = 9; b = 1; xs = [7, 8, 6]; o = { id: 7, t: 'a' }; tag = 'b'; },
		() => { a = 0; xs = [7]; os = [{ id: 3, t: 'cd' }, { id: 5, t: 'b' }, { id: 2, t: 'x y' }, { id: 6, t: 'a' }, { id: 4, t: 'cd' }]; },
		() => { b = 3; f = false; o = { id: 8, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div>{#key a % 2}x{b + 3}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
