<script>
	let a = $state(4);
	let b = $state(7);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([1]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 3, t: 'b' }, { id: 2, t: 'x y' }]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { a = 3; s = 'cd'; f = false; xs = [1, 7, 8]; os = [{ id: 3, t: 'cd' }, { id: 6, t: 'b' }, { id: 2, t: 'q' }, { id: 1, t: 'b' }]; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={f} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
