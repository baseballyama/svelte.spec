<script>
	let a = $state(8);
	let b = $state(7);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([3, 5, 2, 1, 6]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 4, t: 'cd' }, { id: 3, t: 'cd' }, { id: 5, t: 'b' }, { id: 1, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { a = 7; b = 3; s = null; os = [{ id: 6, t: 'a' }, { id: 3, t: 'b' }, { id: 1, t: 'q' }, { id: 2, t: 'a' }, { id: 4, t: 'cd' }]; tag = 'section'; },
		() => { a = 0; b = 0; xs = [2, 1, 7, 6, 3, 8, 5]; os = [{ id: 6, t: 'a' }, { id: 3, t: 'a' }, { id: 2, t: 'a' }, { id: 1, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 7, t: 'a' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><p>{s}|{f}</p>{#if f}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
