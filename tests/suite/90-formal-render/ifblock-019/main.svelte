<script>
	let a = $state(2);
	let b = $state(4);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([2, 3, 4]);
	let os = $state([{ id: 4, t: 'x y' }, { id: 3, t: 'q' }, { id: 5, t: 'q' }, { id: 6, t: 'cd' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { a = 0; b = 0; s = 'x y'; f = false; xs = [4, 3]; os = [{ id: 4, t: 'x y' }, { id: 3, t: 'q' }, { id: 9, t: 'n' }]; },
		() => { a = 6; xs = [4, 3, 8, 7]; os = [{ id: 3, t: 'q' }, { id: 9, t: 'n' }, { id: 4, t: 'x y' }]; o = { id: 6, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div>{#if f}<span>{a + 2}</span>{:else if a * 2}<em>e</em>{b + 3 > 4 ? 'big' : 'small'}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
