<script>
	let a = $state(7);
	let b = $state(0);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([4]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 5, t: 'cd' }, { id: 6, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
