<script>
	let a = $state(5);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([3]);
	let os = $state([{ id: 3, t: 'b' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state(null);
	const steps = [
		() => { a = 0; b = 6; xs = [8, 3, 7]; os = [{ id: 3, t: 'b' }, { id: 9, t: 'n' }]; o = null; tag = 'div'; },
		() => {},
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
