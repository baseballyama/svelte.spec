<script>
	let a = $state(9);
	let b = $state(3);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([6, 2, 3]);
	let os = $state([]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { a = 7; b = 7; xs = [5, 3]; os = [{ id: 1, t: 'cd' }, { id: 2, t: 'a' }, { id: 3, t: 'q' }, { id: 6, t: 'a' }, { id: 5, t: 'q' }]; o = null; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
