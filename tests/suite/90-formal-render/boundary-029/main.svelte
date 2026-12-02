<script>
	let a = $state(4);
	let b = $state(2);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([5, 6, 2, 1, 4]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 5, t: 'x y' }, { id: 3, t: 'x y' }, { id: 1, t: 'q' }, { id: 4, t: 'cd' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state(null);
	const steps = [
		() => { a = 0; s = 'cd'; os = [{ id: 9, t: 'n' }, { id: 2, t: 'a' }, { id: 5, t: 'x y' }]; o = { id: 1, t: 'b' }; tag = 'div'; },
		() => { b = 6; f = true; xs = [2, 4, 5, 1, 3]; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }, { id: 2, t: 'a' }]; },
		() => { a = 6; s = 'b'; xs = [8, 7, 4, 2]; os = [{ id: 2, t: 'a' }, { id: 9, t: 'n' }, { id: 5, t: 'cd' }]; o = { id: 1, t: 'cd' }; tag = null; },
		() => { b = 8; xs = [2, 5, 1]; os = [{ id: 6, t: 'x y' }, { id: 2, t: 'cd' }, { id: 1, t: 'cd' }, { id: 3, t: 'x y' }, { id: 4, t: 'x y' }]; o = { id: 3, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
