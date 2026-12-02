<script>
	let a = $state(0);
	let b = $state(7);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([1, 2]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state(null);
	const steps = [
		() => { a = 1; f = false; o = { id: 8, t: 'x y' }; tag = 'b'; },
		() => { a = 8; xs = [7, 1, 8]; os = [{ id: 2, t: 'x y' }, { id: 1, t: 'a' }, { id: 3, t: 'x y' }]; tag = null; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
