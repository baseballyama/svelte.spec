<script>
	let a = $state(5);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'a' }, { id: 5, t: 'q' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { a = 4; b = 6; os = [{ id: 1, t: 'cd' }, { id: 5, t: 'cd' }, { id: 9, t: 'n' }]; tag = null; },
		() => { a = 2; b = 9; s = 'a'; f = true; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }, { id: 5, t: 'q' }]; o = { id: 7, t: 'q' }; },
		() => { a = 8; f = false; xs = [5, 4, 2]; os = [{ id: 1, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={f} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
