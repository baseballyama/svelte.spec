<script>
	let a = $state(2);
	let b = $state(5);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([2, 6, 5, 4, 3]);
	let os = $state([{ id: 4, t: 'b' }, { id: 1, t: 'a' }, { id: 6, t: 'b' }, { id: 2, t: 'cd' }]);
	let o = $state({ id: 3, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { b = 3; s = 'cd'; xs = [2, 3, 5, 4]; os = [{ id: 1, t: 'b' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
