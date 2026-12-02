<script>
	let a = $state(8);
	let b = $state(4);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([1, 5]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 6, t: 'cd' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 7, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { a = 0; b = 7; xs = [1, 7]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'cd' }]; o = { id: 1, t: 'x y' }; tag = null; },
		() => { a = 5; b = 9; f = false; xs = [1]; os = [{ id: 6, t: 'x y' }]; o = { id: 4, t: 'a' }; tag = 'section'; },
		() => { a = 7; b = 6; s = 'b'; os = [{ id: 6, t: 'b' }]; o = null; },
	];
	let step = 0;
</script>

<output><span class={f ? null : 'p'} class:z={!f}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
