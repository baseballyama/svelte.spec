<script>
	let a = $state(8);
	let b = $state(0);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([3, 1, 6, 2, 5]);
	let os = $state([{ id: 2, t: 'a' }, { id: 1, t: 'a' }, { id: 6, t: 'cd' }, { id: 5, t: 'x y' }]);
	let o = $state({ id: 8, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { b = 9; f = false; xs = [2, 5, 6, 1, 7, 3]; os = [{ id: 2, t: 'cd' }]; o = { id: 2, t: 'x y' }; },
		() => { xs = [8, 2, 7]; os = [{ id: 1, t: 'cd' }]; o = { id: 2, t: 'b' }; tag = 'svg'; },
		() => { b = 5; xs = [8, 7, 2]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }]; },
		() => { xs = [7, 8, 2]; os = [{ id: 9, t: 'b' }, { id: 1, t: 'x y' }]; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#if a + 3}{xs.length > 4 ? 'big' : 'small'}{:else if f}<i>{b * 2}</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
