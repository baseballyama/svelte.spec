<script>
	let a = $state(2);
	let b = $state(5);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([2]);
	let os = $state([{ id: 1, t: 'q' }, { id: 3, t: 'cd' }, { id: 5, t: 'a' }, { id: 4, t: 'q' }, { id: 2, t: 'a' }]);
	let o = $state({ id: 1, t: 'ok' });
	let tag = $state('b');
	const steps = [
		() => { b = 2; xs = [7, 2]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }]; o = null; tag = 'svg'; },
		() => { a = 5; b = 0; s = 'cd'; xs = [2]; os = [{ id: 1, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
