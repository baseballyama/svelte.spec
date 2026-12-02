<script>
	let a = $state(8);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'b' }, { id: 5, t: 'a' }, { id: 1, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 6; b = 7; xs = [3, 5, 6, 4, 2]; os = [{ id: 3, t: 'b' }]; o = { id: 8, t: 'a' }; tag = 'svg'; },
		() => { f = true; xs = [3, 7]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'cd' }]; o = { id: 1, t: 'b' }; tag = null; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
