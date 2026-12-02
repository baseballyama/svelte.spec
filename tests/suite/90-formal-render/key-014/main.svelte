<script>
	let a = $state(8);
	let b = $state(0);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([1, 2]);
	let os = $state([{ id: 3, t: 'q' }, { id: 1, t: 'cd' }, { id: 6, t: 'b' }, { id: 5, t: 'x y' }, { id: 2, t: 'a' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { s = 'a'; os = [{ id: 3, t: 'a' }, { id: 9, t: 'n' }, { id: 1, t: 'cd' }, { id: 6, t: 'x y' }]; tag = 'section'; },
		() => { a = 0; xs = [4, 1]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'q' }, { id: 1, t: 'cd' }]; o = { id: 8, t: 'x y' }; tag = 'span'; },
		() => { b = 2; s = 'q'; xs = [6, 4, 5, 2, 1]; os = [{ id: 3, t: 'q' }, { id: 9, t: 'cd' }]; o = { id: 1, t: 'cd' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#key a % 2}x{a % 3}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
