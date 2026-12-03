<script>
	let a = $state(2);
	let b = $state(1);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 4, t: 'a' }, { id: 5, t: 'q' }]);
	let o = $state({ id: 5, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { b = 3; xs = [2, 4, 5]; os = [{ id: 2, t: 'cd' }, { id: 4, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 9, t: 'a' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
