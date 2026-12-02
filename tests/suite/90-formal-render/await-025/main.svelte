<script>
	let a = $state(2);
	let b = $state(3);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([6, 4]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 2, t: 'a' }, { id: 5, t: 'x y' }, { id: 6, t: 'x y' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 8; b = 7; f = true; xs = [4, 7, 6]; tag = 'svg'; },
		() => { s = 'x y'; xs = [4]; os = [{ id: 1, t: 'cd' }, { id: 2, t: 'a' }]; o = { id: 2, t: 'x y' }; },
		() => { b = 3; s = 'q'; os = [{ id: 2, t: 'q' }, { id: 1, t: 'cd' }]; o = null; },
		() => { a = 1; b = 6; xs = []; os = [{ id: 1, t: 'b' }, { id: 2, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div>{#await os then v}<span>{v.length}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
