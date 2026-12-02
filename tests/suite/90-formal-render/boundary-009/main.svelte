<script>
	let a = $state(4);
	let b = $state(3);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 6, t: 'cd' }, { id: 2, t: 'a' }, { id: 1, t: 'a' }, { id: 5, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 1; b = 0; xs = [6, 4, 3, 2, 5]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'cd' }, { id: 2, t: 'a' }]; tag = 'div'; },
		() => { b = 9; f = false; xs = [6, 7, 4, 3]; o = { id: 3, t: 'q' }; },
		() => { f = true; xs = [6, 7]; os = []; tag = 'svg'; },
		() => { s = 'q'; xs = [4, 1]; os = [{ id: 6, t: 'cd' }, { id: 3, t: 'b' }, { id: 1, t: 'b' }, { id: 5, t: 'cd' }, { id: 4, t: 'b' }]; o = { id: 5, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
