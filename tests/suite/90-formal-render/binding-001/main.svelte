<script>
	let a = $state(7);
	let b = $state(0);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([4, 5, 2, 6, 1]);
	let os = $state([{ id: 4, t: 'x y' }]);
	let o = $state({ id: 7, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { a = 2; s = 'b'; xs = [2, 5, 7, 8, 4]; os = [{ id: 3, t: 'x y' }, { id: 5, t: 'q' }, { id: 6, t: 'x y' }, { id: 1, t: 'q' }, { id: 4, t: 'a' }]; o = { id: 7, t: 'q' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={f} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
