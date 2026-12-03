<script>
	let a = $state(4);
	let b = $state(3);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([3]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 1, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { xs = [3, 7]; os = [{ id: 3, t: 'x y' }, { id: 6, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={f} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
