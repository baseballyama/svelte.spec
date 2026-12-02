<script>
	let a = $state(8);
	let b = $state(5);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([5, 6, 4]);
	let os = $state([{ id: 2, t: 'b' }, { id: 4, t: 'b' }, { id: 3, t: 'cd' }, { id: 6, t: 'q' }, { id: 1, t: 'b' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('span');
	const steps = [
		() => { b = 0; xs = [7, 4, 6, 5]; o = null; },
		() => { s = 'cd'; xs = [1]; os = [{ id: 4, t: 'cd' }, { id: 2, t: 'b' }, { id: 3, t: 'cd' }]; o = { id: 6, t: 'q' }; },
		() => { a = 3; b = 8; s = 'b'; os = [{ id: 2, t: 'b' }, { id: 4, t: 'cd' }]; tag = null; },
		() => { a = 0; f = true; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
