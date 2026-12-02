<script>
	let a = $state(5);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([3, 2, 4, 5, 1]);
	let os = $state([{ id: 6, t: 'a' }, { id: 1, t: 'cd' }, { id: 5, t: 'a' }, { id: 4, t: 'a' }, { id: 3, t: 'q' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('div');
	const steps = [
		() => { s = 'q'; xs = [7, 3, 2, 4, 8]; tag = 'span'; },
		() => { s = 'x y'; xs = []; os = [{ id: 6, t: 'a' }, { id: 1, t: 'b' }, { id: 9, t: 'n' }]; },
		() => { b = 8; f = false; xs = [3, 2, 1, 4, 5]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }]; o = null; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
