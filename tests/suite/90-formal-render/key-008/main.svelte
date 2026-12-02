<script>
	let a = $state(2);
	let b = $state(8);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 6, t: 'cd' }, { id: 3, t: 'b' }, { id: 5, t: 'b' }, { id: 4, t: 'cd' }]);
	let o = $state({ id: 6, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { s = 'a'; f = false; os = []; o = { id: 2, t: 'x y' }; tag = 'section'; },
		() => { a = 9; o = { id: 8, t: 'cd' }; },
		() => { a = 6; xs = [4, 2, 6]; o = { id: 7, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><div>{#key a}{a}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
