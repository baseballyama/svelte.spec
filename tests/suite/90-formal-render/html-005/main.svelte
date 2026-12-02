<script>
	let a = $state(2);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([3]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 6; b = 7; os = [{ id: 2, t: 'q' }, { id: 1, t: 'a' }, { id: 3, t: 'cd' }]; o = { id: 9, t: 'cd' }; tag = null; },
		() => { a = 8; s = 'a'; os = [{ id: 2, t: 'x y' }]; },
		() => { a = 4; b = 4; xs = [7, 3]; o = null; },
	];
	let step = 0;
</script>

<output><div>{@html s}</div></output>
<button onclick={() => steps[step++]()}>next</button>
