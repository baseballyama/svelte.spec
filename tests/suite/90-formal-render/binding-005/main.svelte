<script>
	let a = $state(8);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4, 1, 2]);
	let os = $state([{ id: 5, t: 'b' }, { id: 6, t: 'a' }, { id: 1, t: 'q' }, { id: 2, t: 'q' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 6, t: 'x y' });
	let tag = $state(null);
	const steps = [
		() => { b = 4; os = [{ id: 5, t: 'b' }, { id: 2, t: 'x y' }]; o = null; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
