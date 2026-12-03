<script>
	let a = $state(2);
	let b = $state(8);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([1, 4, 5, 6, 3]);
	let os = $state([{ id: 5, t: 'x y' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { b = 3; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'b' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
