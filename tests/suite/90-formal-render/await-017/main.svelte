<script>
	let a = $state(0);
	let b = $state(7);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 6, t: 'x y' }, { id: 4, t: 'cd' }]);
	let o = $state({ id: 8, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { a = 4; b = 2; f = true; os = [{ id: 2, t: 'x y' }]; },
		() => { b = 3; f = false; xs = [4, 6, 3]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'a' }]; o = { id: 8, t: 'a' }; },
		() => { os = [{ id: 9, t: 'b' }]; },
	];
	let step = 0;
</script>

<output><div>{#await a then v}<span>{v + ''}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
