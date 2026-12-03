<script>
	let a = $state(9);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6, 4, 1, 2]);
	let os = $state([{ id: 2, t: 'b' }, { id: 1, t: 'cd' }, { id: 4, t: 'q' }, { id: 3, t: 'b' }, { id: 5, t: 'cd' }]);
	let o = $state({ id: 4, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { b = 3; s = null; xs = [6, 4, 7, 2, 1]; os = [{ id: 5, t: 'b' }, { id: 6, t: 'cd' }, { id: 4, t: 'x y' }, { id: 2, t: 'b' }, { id: 3, t: 'x y' }]; o = { id: 3, t: 'b' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
