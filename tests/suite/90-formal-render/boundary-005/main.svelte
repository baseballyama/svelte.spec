<script>
	let a = $state(5);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([4, 3]);
	let os = $state([{ id: 5, t: 'x y' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state(null);
	const steps = [
		() => { a = 8; s = 'cd'; xs = [4]; os = [{ id: 5, t: 'q' }]; },
		() => { s = 'a'; xs = [7, 4]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'cd' }]; o = { id: 9, t: 'b' }; },
		() => { b = 2; f = false; xs = [2, 3, 4, 5, 1]; o = { id: 3, t: 'a' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
