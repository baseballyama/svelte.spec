<script>
	let a = $state(6);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([{ id: 6, t: 'q' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('svg');
	const steps = [
		() => { a = 4; xs = [7, 6]; o = null; tag = 'div'; },
		() => { a = 6; s = 'q'; f = false; xs = [5, 3]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'b' }]; tag = 'section'; },
		() => { a = 1; b = 4; s = 'b'; os = [{ id: 9, t: 'q' }]; o = { id: 8, t: 'b' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
