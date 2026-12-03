<script>
	let a = $state(9);
	let b = $state(7);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([3]);
	let os = $state([]);
	let o = $state({ id: 9, t: 'a' });
	let tag = $state('div');
	const steps = [
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
