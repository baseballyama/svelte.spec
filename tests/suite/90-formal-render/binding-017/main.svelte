<script>
	let a = $state(4);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([2, 6, 1]);
	let os = $state([{ id: 1, t: 'x y' }]);
	let o = $state({ id: 8, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { s = null; xs = [4]; os = [{ id: 4, t: 'a' }]; o = { id: 4, t: 'cd' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
