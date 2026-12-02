<script>
	let a = $state(5);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([6, 3, 5]);
	let os = $state([{ id: 3, t: 'x y' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state(null);
	const steps = [
		() => { xs = [7, 3, 6]; },
		() => { a = 1; s = 'x y'; f = false; xs = [2, 5, 1]; os = [{ id: 3, t: 'cd' }]; tag = 'span'; },
		() => { a = 4; s = 'a'; xs = [7, 2]; os = [{ id: 4, t: 'q' }, { id: 3, t: 'cd' }, { id: 5, t: 'a' }, { id: 1, t: 'x y' }, { id: 2, t: 'cd' }]; o = null; tag = 'svg'; },
		() => { a = 0; b = 0; f = true; xs = [7]; os = []; o = { id: 6, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
