<script>
	let a = $state(3);
	let b = $state(8);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 1, 4, 3]);
	let os = $state([{ id: 6, t: 'q' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('div');
	const steps = [
		() => { a = 0; b = 9; s = 'a'; xs = [2, 1]; os = [{ id: 6, t: 'a' }]; tag = 'b'; },
		() => { a = 7; b = 4; f = true; xs = [7, 2]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'q' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
