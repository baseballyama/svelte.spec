<script>
	let a = $state(4);
	let b = $state(6);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([2, 1, 3, 6, 4]);
	let os = $state([{ id: 2, t: 'b' }, { id: 3, t: 'q' }, { id: 1, t: 'cd' }, { id: 4, t: 'cd' }, { id: 6, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 8; s = null; f = false; xs = [1, 8, 7, 2]; os = [{ id: 3, t: 'q' }, { id: 1, t: 'x y' }, { id: 6, t: 'x y' }, { id: 2, t: 'q' }, { id: 4, t: 'cd' }]; o = { id: 1, t: 'cd' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={f} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
