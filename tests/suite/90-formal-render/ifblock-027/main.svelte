<script>
	let a = $state(7);
	let b = $state(5);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([4]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { f = true; xs = [7, 4]; os = [{ id: 3, t: 'q' }, { id: 2, t: 'b' }, { id: 4, t: 'x y' }]; o = null; },
		() => { s = 'q'; xs = [4, 7]; os = [{ id: 2, t: 'cd' }, { id: 4, t: 'q' }, { id: 6, t: 'cd' }, { id: 1, t: 'q' }, { id: 5, t: 'a' }]; tag = 'div'; },
		() => { b = 1; os = [{ id: 4, t: 'q' }, { id: 6, t: 'cd' }, { id: 2, t: 'cd' }, { id: 5, t: 'a' }, { id: 1, t: 'q' }]; },
		() => { b = 6; s = 'b'; f = false; xs = [6, 1, 2, 3]; os = [{ id: 2, t: 'cd' }, { id: 6, t: 'cd' }, { id: 4, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'b' }; tag = null; },
	];
	let step = 0;
</script>

<output><div>{#if f}<span>{a * 2}</span>{:else if !f}<div data-v={xs.length}><div>y z{xs.length}</div></div>{:else if xs.length % 2 === 0}<div><em>e</em>{a}</div>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
