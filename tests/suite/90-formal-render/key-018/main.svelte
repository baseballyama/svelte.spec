<script>
	let a = $state(9);
	let b = $state(2);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([4, 2]);
	let os = $state([{ id: 6, t: 'q' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { b = 9; s = 'x y'; f = false; xs = [4, 8, 7, 2]; tag = 'section'; },
		() => { b = 0; os = [{ id: 6, t: 'q' }, { id: 9, t: 'n' }, { id: 3, t: 'x y' }]; o = { id: 8, t: 'x y' }; },
		() => { b = 7; os = [{ id: 6, t: 'q' }]; },
		() => { b = 5; s = 'cd'; xs = [4, 7, 8]; os = [{ id: 2, t: 'x y' }, { id: 1, t: 'cd' }, { id: 3, t: 'x y' }, { id: 6, t: 'q' }, { id: 5, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div>{#key s}w{!f}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
