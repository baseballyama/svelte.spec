<script>
	let a = $state(0);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([1]);
	let os = $state([{ id: 3, t: 'a' }, { id: 2, t: 'x y' }, { id: 5, t: 'b' }, { id: 1, t: 'b' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('section');
	const steps = [
		() => { a = 2; s = 'q'; os = [{ id: 2, t: 'x y' }, { id: 3, t: 'a' }]; o = null; },
		() => { a = 7; b = 6; os = [{ id: 6, t: 'cd' }, { id: 2, t: 'q' }, { id: 5, t: 'cd' }, { id: 1, t: 'a' }, { id: 3, t: 'cd' }]; tag = 'svg'; },
		() => { a = 3; os = [{ id: 1, t: 'x y' }, { id: 2, t: 'a' }, { id: 3, t: 'a' }]; o = { id: 6, t: 'a' }; tag = 'div'; },
		() => { a = 8; b = 8; s = 'x y'; xs = [7, 8, 1]; os = [{ id: 2, t: 'b' }, { id: 5, t: 'q' }, { id: 1, t: 'q' }, { id: 3, t: 'q' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
