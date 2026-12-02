<script>
	let a = $state(9);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('section');
	const steps = [
		() => { b = 4; tag = null; },
		() => { a = 6; xs = [3, 6, 4, 2]; o = { id: 2, t: 'cd' }; tag = 'div'; },
		() => { b = 8; f = true; xs = [6, 7, 3]; os = [{ id: 4, t: 'b' }, { id: 5, t: 'a' }, { id: 3, t: 'a' }, { id: 6, t: 'cd' }, { id: 2, t: 'a' }]; tag = 'b'; },
		() => { b = 0; xs = [7, 6]; os = [{ id: 2, t: 'a' }, { id: 4, t: 'cd' }]; o = { id: 8, t: 'cd' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
