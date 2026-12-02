<script>
	let a = $state(9);
	let b = $state(6);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6, 4, 1, 5]);
	let os = $state([{ id: 4, t: 'x y' }]);
	let o = $state({ id: 3, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { b = 4; s = 'a'; f = true; xs = [7, 8, 4, 6, 1, 5]; o = null; },
		() => { s = 'x y'; xs = [1, 8, 6, 4, 7, 5]; os = [{ id: 4, t: 'q' }]; tag = 'svg'; },
		() => { a = 0; s = 'b'; f = false; xs = [7, 1, 8]; o = { id: 9, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div>{#if b % 3 > 3}<div><em>e</em>{xs.length > 4 ? 'big' : 'small'}</div>{:else if !f}<div>y z{'z'}</div>{:else}<em>e</em>{a + 3}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
