<script>
	let a = $state(5);
	let b = $state(9);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 4, t: 'b' }, { id: 1, t: 'b' }, { id: 2, t: 'cd' }, { id: 6, t: 'a' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 0; b = 8; s = 'b'; xs = [6, 5]; os = [{ id: 5, t: 'cd' }]; tag = 'svg'; },
		() => { a = 6; s = 'q'; xs = [6, 5, 7]; o = { id: 1, t: 'a' }; tag = null; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
