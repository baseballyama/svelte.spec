<script>
	let a = $state(9);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([3, 6]);
	let os = $state([{ id: 6, t: 'b' }, { id: 4, t: 'b' }]);
	let o = $state({ id: 4, t: 'cd' });
	let tag = $state('b');
	const steps = [
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={a} /><p>{s}|{a}</p>{#if a}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
