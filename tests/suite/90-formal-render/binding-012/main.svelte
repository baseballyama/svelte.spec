<script>
	let a = $state(4);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([2, 4, 6]);
	let os = $state([{ id: 2, t: 'a' }, { id: 5, t: 'b' }, { id: 6, t: 'cd' }, { id: 3, t: 'q' }, { id: 1, t: 'a' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 5; b = 3; s = 'q'; xs = [2, 8, 4, 7, 6]; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }, { id: 6, t: 'b' }, { id: 2, t: 'cd' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={f} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
