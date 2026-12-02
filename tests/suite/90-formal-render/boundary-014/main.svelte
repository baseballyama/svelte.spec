<script>
	let a = $state(8);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 4, t: 'q' }, { id: 3, t: 'x y' }, { id: 2, t: 'cd' }, { id: 6, t: 'q' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('div');
	const steps = [
		() => { a = 0; b = 5; os = [{ id: 5, t: 'cd' }, { id: 4, t: 'q' }]; tag = null; },
		() => { a = 5; b = 6; s = 'q'; },
		() => { a = 9; s = 'x y'; f = true; xs = [6, 5, 3]; os = [{ id: 5, t: 'q' }, { id: 4, t: 'q' }]; },
		() => { a = 0; b = 7; xs = [3, 5, 6]; os = [{ id: 4, t: 'x y' }, { id: 5, t: 'cd' }, { id: 6, t: 'cd' }, { id: 1, t: 'cd' }, { id: 2, t: 'b' }]; o = { id: 9, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
