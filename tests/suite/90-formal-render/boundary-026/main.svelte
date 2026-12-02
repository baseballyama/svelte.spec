<script>
	let a = $state(9);
	let b = $state(5);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4, 6]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('div');
	const steps = [
		() => { a = 5; b = 6; s = 'cd'; xs = [6, 4]; tag = null; },
		() => { a = 7; xs = [8, 7, 6]; os = [{ id: 2, t: 'a' }, { id: 4, t: 'cd' }, { id: 6, t: 'q' }, { id: 1, t: 'q' }]; },
		() => { xs = [7, 8]; os = [{ id: 5, t: 'b' }, { id: 1, t: 'q' }, { id: 6, t: 'cd' }, { id: 2, t: 'x y' }]; o = { id: 6, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
