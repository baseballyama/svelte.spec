<script>
	let a = $state(3);
	let b = $state(4);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([3, 2, 5]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 3, t: 'a' }, { id: 1, t: 'x y' }, { id: 6, t: 'q' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
