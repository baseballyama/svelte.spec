<script>
	let a = $state(9);
	let b = $state(9);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 6, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 1; b = 7; xs = [6, 5, 3]; },
		() => { a = 0; b = 6; s = 'cd'; xs = [6, 5]; os = [{ id: 2, t: 'q' }, { id: 3, t: 'cd' }, { id: 5, t: 'b' }, { id: 4, t: 'b' }, { id: 6, t: 'b' }]; o = { id: 7, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
