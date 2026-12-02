<script>
	let a = $state(7);
	let b = $state(5);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([5, 1]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 5, t: 'cd' }, { id: 6, t: 'x y' }, { id: 1, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { f = false; xs = [2, 5, 6, 3, 1]; os = [{ id: 5, t: 'cd' }, { id: 9, t: 'n' }, { id: 6, t: 'x y' }, { id: 1, t: 'cd' }, { id: 2, t: 'a' }]; o = { id: 2, t: 'a' }; },
		() => { a = 4; b = 1; s = 'x y'; xs = [6, 2, 5]; },
		() => { a = 0; xs = [6, 7]; os = [{ id: 6, t: 'x y' }, { id: 9, t: 'n' }, { id: 2, t: 'b' }, { id: 1, t: 'x y' }, { id: 5, t: 'a' }]; tag = 'b'; },
		() => { b = 8; os = [{ id: 9, t: 'n' }, { id: 1, t: 'b' }, { id: 6, t: 'a' }, { id: 2, t: 'x y' }]; o = { id: 1, t: 'x y' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><span class={f ? null : 'p'} class:big={!f} class:z={xs.length > 4}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
