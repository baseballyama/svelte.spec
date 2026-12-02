<script>
	let a = $state(7);
	let b = $state(8);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([5]);
	let os = $state([{ id: 4, t: 'a' }, { id: 2, t: 'x y' }, { id: 6, t: 'x y' }, { id: 5, t: 'a' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { s = 'cd'; os = [{ id: 6, t: 'a' }, { id: 4, t: 'a' }, { id: 2, t: 'x y' }]; },
		() => { a = 4; b = 6; s = 'x y'; f = true; xs = [8, 7, 5]; os = [{ id: 4, t: 'a' }, { id: 6, t: 'x y' }]; o = { id: 7, t: 'x y' }; tag = 'b'; },
		() => { b = 4; s = 'b'; xs = [8, 7]; os = [{ id: 4, t: 'a' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><span class={f ? null : 'p'} class:z={a + 2 > 3}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
