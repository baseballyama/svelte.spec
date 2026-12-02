<script>
	let a = $state(8);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([1, 3, 6]);
	let os = $state([{ id: 4, t: 'a' }, { id: 6, t: 'q' }, { id: 5, t: 'q' }, { id: 2, t: 'cd' }]);
	let o = $state({ id: 6, t: 'x y' });
	let tag = $state('span');
	const steps = [
		() => { a = 7; b = 2; f = false; xs = [1, 7]; os = [{ id: 5, t: 'cd' }]; o = { id: 3, t: 'q' }; },
		() => { a = 1; s = 'a'; xs = [5, 6, 3]; os = [{ id: 5, t: 'b' }]; o = { id: 5, t: 'cd' }; },
		() => { a = 7; s = 'b'; os = [{ id: 5, t: 'cd' }]; o = null; },
	];
	let step = 0;
</script>

<output><span class={f ? null : 'p'} class:z={b + 1 > 3}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
