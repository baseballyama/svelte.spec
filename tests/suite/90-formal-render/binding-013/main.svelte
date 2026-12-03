<script>
	let a = $state(1);
	let b = $state(8);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([2, 4, 1]);
	let os = $state([{ id: 3, t: 'q' }, { id: 6, t: 'a' }, { id: 1, t: 'x y' }, { id: 5, t: 'a' }, { id: 2, t: 'x y' }]);
	let o = $state({ id: 5, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { a = 6; b = 2; s = null; xs = [4, 2, 1, 3]; },
		() => { a = 0; f = true; xs = [3, 4, 2, 1]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }, { id: 3, t: 'q' }]; tag = 'section'; },
		() => { a = 5; xs = [2, 3, 4]; o = { id: 5, t: 'b' }; tag = 'b'; },
		() => { b = 3; s = 'a'; f = false; xs = [3, 2]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 3, t: 'cd' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
