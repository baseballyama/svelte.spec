<script>
	let a = $state(5);
	let b = $state(4);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([4, 5, 2, 1, 6]);
	let os = $state([{ id: 1, t: 'a' }]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('span');
	const steps = [
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={f} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
