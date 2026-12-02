<script>
	let a = $state(3);
	let b = $state(3);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([3, 5, 1, 2]);
	let os = $state([]);
	let o = $state({ id: 3, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { a = 2; xs = [5, 3]; },
		() => { s = 'q'; os = [{ id: 6, t: 'a' }, { id: 1, t: 'x y' }]; o = { id: 2, t: 'b' }; },
		() => { a = 5; xs = [7, 8, 5, 3]; os = [{ id: 6, t: 'a' }]; },
	];
	let step = 0;
</script>

<output><span class={f ? null : 'p'} class:on={a + 2 % 2 === 0} class:big={b + 1 % 2 === 0}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
