<script>
	let a = $state(7);
	let b = $state(2);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'a' }, { id: 3, t: 'q' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('svg');
	const steps = [
		() => { a = 2; b = 1; f = false; xs = [3, 5, 6, 4, 2]; os = [{ id: 4, t: 'x y' }, { id: 3, t: 'q' }, { id: 9, t: 'n' }]; },
		() => { b = 4; xs = [8, 7, 3]; os = [{ id: 4, t: 'x y' }]; o = { id: 7, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><div>{#if f}<em>e</em>{b % 3}{:else if xs.length % 2 === 0}x{xs.length > 4 ? 'big' : 'small'}{:else if !f}y z{f}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
