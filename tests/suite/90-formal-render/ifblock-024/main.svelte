<script>
	let a = $state(0);
	let b = $state(7);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'a' }, { id: 4, t: 'b' }, { id: 3, t: 'cd' }, { id: 5, t: 'cd' }, { id: 2, t: 'cd' }]);
	let o = $state({ id: 3, t: 'a' });
	let tag = $state('section');
	const steps = [
		() => { a = 5; b = 0; f = false; os = [{ id: 2, t: 'x y' }, { id: 5, t: 'x y' }, { id: 6, t: 'cd' }, { id: 4, t: 'x y' }, { id: 1, t: 'q' }]; o = { id: 3, t: 'cd' }; tag = 'svg'; },
		() => { b = 2; s = 'x y'; xs = [2, 1]; os = [{ id: 2, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div>{#if f}<em>e</em>{!f}{:else if xs.length % 2 === 0}<em>e</em>{b + 2 > 4 ? 'big' : 'small'}{:else if !f}x{b % 3}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
