<script>
	let a = $state(5);
	let b = $state(0);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 6, t: 'b' }, { id: 4, t: 'x y' }, { id: 2, t: 'q' }, { id: 5, t: 'a' }, { id: 1, t: 'x y' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('span');
	const steps = [
		() => { s = 'cd'; f = false; os = [{ id: 6, t: 'b' }, { id: 5, t: 'a' }, { id: 9, t: 'n' }, { id: 2, t: 'x y' }, { id: 4, t: 'x y' }]; o = null; tag = 'section'; },
		() => { b = 4; s = 'b'; xs = [6, 5]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'cd' }, { id: 5, t: 'b' }, { id: 4, t: 'x y' }, { id: 6, t: 'b' }]; },
		() => { s = 'x y'; f = true; os = [{ id: 6, t: 'x y' }, { id: 2, t: 'cd' }, { id: 9, t: 'a' }, { id: 4, t: 'x y' }, { id: 5, t: 'cd' }]; tag = 'div'; },
		() => { b = 3; s = 'a'; xs = [6]; os = [{ id: 6, t: 'x y' }]; o = { id: 7, t: 'q' }; tag = null; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
