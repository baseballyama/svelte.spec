<script>
	let a = $state(6);
	let b = $state(8);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 6, 3, 4]);
	let os = $state([{ id: 1, t: 'b' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 7; b = 7; xs = [4, 7, 2, 3, 6]; tag = 'b'; },
		() => { a = 0; b = 9; xs = [3, 2, 8, 6, 7, 4]; os = [{ id: 1, t: 'x y' }, { id: 9, t: 'n' }]; },
		() => { s = 'cd'; xs = [6, 2, 3, 8]; os = [{ id: 1, t: 'x y' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>{#if b * 2}<em>e</em>{b + 1}{:else if xs.length % 2 === 0}{xs.length}{:else if !f}<em>e</em>{s}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
