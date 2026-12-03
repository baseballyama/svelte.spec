<script>
	let a = $state(3);
	let b = $state(9);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 2, t: 'b' });
	let tag = $state(null);
	const steps = [
		() => { b = 6; s = 'x y'; os = [{ id: 5, t: 'a' }]; o = { id: 2, t: 'cd' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={f} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
