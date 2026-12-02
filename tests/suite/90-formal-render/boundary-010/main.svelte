<script>
	let a = $state(5);
	let b = $state(0);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([3]);
	let os = $state([{ id: 4, t: 'a' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state(null);
	const steps = [
		() => { b = 7; s = 'x y'; o = { id: 2, t: 'cd' }; tag = 'svg'; },
		() => { xs = []; os = [{ id: 4, t: 'cd' }]; },
		() => { a = 0; f = true; os = [{ id: 9, t: 'n' }, { id: 4, t: 'cd' }]; tag = null; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
