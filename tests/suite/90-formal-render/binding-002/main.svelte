<script>
	let a = $state(5);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([1, 4]);
	let os = $state([]);
	let o = $state({ id: 9, t: 'q' });
	let tag = $state('b');
	const steps = [
		() => { b = 8; os = [{ id: 3, t: 'cd' }, { id: 2, t: 'x y' }, { id: 6, t: 'q' }, { id: 4, t: 'a' }]; tag = 'svg'; },
		() => { a = 7; b = 5; s = 'b'; f = true; xs = [4, 7, 1]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'b' }]; o = { id: 4, t: 'q' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
