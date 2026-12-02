<script>
	let a = $state(0);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([2, 3, 5, 1, 4]);
	let os = $state([{ id: 2, t: 'a' }, { id: 3, t: 'b' }, { id: 5, t: 'x y' }, { id: 1, t: 'x y' }, { id: 4, t: 'cd' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('div');
	const steps = [
		() => { a = 6; f = false; xs = [2, 7, 1, 3, 5, 8]; os = [{ id: 3, t: 'b' }, { id: 4, t: 'cd' }, { id: 5, t: 'x y' }, { id: 2, t: 'a' }, { id: 1, t: 'x y' }]; },
		() => { xs = [4, 3, 5, 6, 2]; },
		() => { b = 3; xs = [3, 4, 7]; os = [{ id: 3, t: 'q' }]; o = null; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
