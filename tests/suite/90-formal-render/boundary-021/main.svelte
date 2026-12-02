<script>
	let a = $state(7);
	let b = $state(2);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([3, 5, 1]);
	let os = $state([{ id: 6, t: 'q' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('div');
	const steps = [
		() => { a = 4; xs = [1, 5, 3]; o = null; tag = 'svg'; },
		() => { a = 2; b = 9; f = false; xs = [1, 3, 5]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }]; },
		() => { s = 'a'; xs = [1, 7, 8]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'b' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
