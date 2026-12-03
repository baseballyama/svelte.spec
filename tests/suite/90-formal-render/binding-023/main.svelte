<script>
	let a = $state(8);
	let b = $state(9);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([5, 4, 1, 2]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 1, t: 'x y' }]);
	let o = $state({ id: 9, t: 'x y' });
	let tag = $state('section');
	const steps = [
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
