<script>
	let a = $state(8);
	let b = $state(4);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 9; os = [{ id: 1, t: 'cd' }, { id: 4, t: 'x y' }, { id: 2, t: 'q' }, { id: 6, t: 'x y' }]; tag = 'section'; },
		() => { a = 5; b = 8; xs = [1]; os = [{ id: 2, t: 'q' }, { id: 9, t: 'n' }, { id: 4, t: 'x y' }, { id: 1, t: 'cd' }]; },
		() => { s = 'q'; xs = [2]; os = [{ id: 2, t: 'q' }, { id: 4, t: 'x y' }, { id: 9, t: 'q' }]; o = { id: 3, t: 'b' }; },
		() => { a = 3; b = 0; xs = [2, 8, 7]; os = [{ id: 9, t: 'q' }, { id: 2, t: 'q' }, { id: 4, t: 'b' }]; o = null; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
