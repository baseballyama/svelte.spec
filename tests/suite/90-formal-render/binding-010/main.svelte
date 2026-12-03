<script>
	let a = $state(8);
	let b = $state(3);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([4, 5]);
	let os = $state([{ id: 4, t: 'a' }, { id: 3, t: 'x y' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 7, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { a = 9; s = 'q'; xs = [8, 7, 4]; os = [{ id: 4, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
