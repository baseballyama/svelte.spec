<script>
	let a = $state(5);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([2]);
	let os = $state([{ id: 1, t: 'b' }, { id: 2, t: 'x y' }, { id: 6, t: 'x y' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 3, t: 'q' });
	let tag = $state('span');
	const steps = [
		() => { a = 4; xs = [7, 2]; os = [{ id: 4, t: 'x y' }, { id: 1, t: 'cd' }, { id: 2, t: 'b' }, { id: 3, t: 'cd' }, { id: 5, t: 'b' }]; o = { id: 1, t: 'a' }; },
		() => { f = false; xs = [7, 8]; os = [{ id: 3, t: 'q' }, { id: 2, t: 'b' }, { id: 1, t: 'q' }, { id: 4, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 9, t: 'q' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
