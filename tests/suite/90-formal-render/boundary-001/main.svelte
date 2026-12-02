<script>
	let a = $state(3);
	let b = $state(9);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([1, 5]);
	let os = $state([{ id: 3, t: 'q' }, { id: 2, t: 'x y' }, { id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 4; b = 8; s = 'b'; xs = [1, 8, 7]; tag = 'svg'; },
		() => { a = 7; s = 'x y'; xs = [7, 1]; os = [{ id: 3, t: 'x y' }, { id: 2, t: 'cd' }]; o = { id: 9, t: 'cd' }; tag = 'span'; },
		() => { a = 0; s = 'cd'; xs = [1, 7]; os = [{ id: 3, t: 'x y' }, { id: 9, t: 'n' }]; o = null; tag = null; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
