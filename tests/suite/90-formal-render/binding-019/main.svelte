<script>
	let a = $state(1);
	let b = $state(4);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([1]);
	let os = $state([{ id: 1, t: 'b' }, { id: 6, t: 'cd' }, { id: 3, t: 'a' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { os = [{ id: 3, t: 'q' }, { id: 6, t: 'x y' }, { id: 1, t: 'b' }]; o = { id: 7, t: 'b' }; },
		() => { a = 7; b = 3; xs = [8, 1, 7]; os = [{ id: 6, t: 'x y' }, { id: 3, t: 'x y' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
