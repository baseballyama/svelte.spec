<script>
	let a = $state(9);
	let b = $state(7);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'b' }, { id: 2, t: 'b' }, { id: 3, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 4; s = 'x y'; xs = [1, 6]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'x y' }]; o = { id: 7, t: 'a' }; },
		() => { a = 0; b = 3; s = 'q'; os = [{ id: 1, t: 'b' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div>{#await s then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
