<script>
	let a = $state(7);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([5, 2, 3]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state(null);
	const steps = [
		() => { s = 'q'; os = [{ id: 3, t: 'a' }, { id: 1, t: 'x y' }, { id: 2, t: 'b' }, { id: 6, t: 'x y' }]; o = null; },
		() => { a = 9; s = 'b'; os = [{ id: 2, t: 'b' }, { id: 1, t: 'a' }, { id: 3, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
