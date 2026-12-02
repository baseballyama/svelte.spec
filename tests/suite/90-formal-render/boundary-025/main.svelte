<script>
	let a = $state(0);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([1, 2, 5, 4]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('b');
	const steps = [
		() => { f = true; xs = [4, 5, 7, 2, 1]; os = [{ id: 2, t: 'x y' }, { id: 5, t: 'cd' }, { id: 6, t: 'x y' }, { id: 4, t: 'q' }, { id: 3, t: 'x y' }]; o = null; },
		() => { a = 8; b = 2; s = 'x y'; f = false; o = { id: 6, t: 'b' }; },
		() => { f = true; xs = []; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }]; o = null; tag = 'div'; },
		() => { a = 4; xs = [1, 6, 4, 5]; os = [{ id: 9, t: 'cd' }, { id: 2, t: 'x y' }]; o = { id: 1, t: 'a' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
