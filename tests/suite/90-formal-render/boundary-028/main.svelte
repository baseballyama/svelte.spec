<script>
	let a = $state(6);
	let b = $state(1);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([5, 1, 6]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state(null);
	const steps = [
		() => { b = 2; xs = [1, 7, 5, 6]; os = [{ id: 2, t: 'cd' }, { id: 6, t: 'q' }, { id: 1, t: 'b' }, { id: 5, t: 'x y' }, { id: 4, t: 'q' }]; tag = 'section'; },
		() => { a = 9; s = 'cd'; xs = [1, 5, 7]; os = [{ id: 2, t: 'q' }, { id: 4, t: 'q' }, { id: 1, t: 'b' }, { id: 5, t: 'q' }, { id: 9, t: 'n' }, { id: 6, t: 'b' }]; o = { id: 6, t: 'cd' }; tag = 'b'; },
		() => { s = 'q'; f = false; xs = [1, 7, 5]; os = [{ id: 2, t: 'cd' }]; o = { id: 1, t: 'q' }; },
		() => { xs = []; o = { id: 1, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
