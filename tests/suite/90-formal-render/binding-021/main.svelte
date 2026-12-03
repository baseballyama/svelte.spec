<script>
	let a = $state(9);
	let b = $state(2);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([1]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 5, t: 'q' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { xs = [1, 8, 7]; os = [{ id: 1, t: 'a' }, { id: 6, t: 'b' }, { id: 3, t: 'b' }]; o = { id: 9, t: 'x y' }; tag = 'div'; },
		() => { b = 1; s = 'q'; xs = [1, 6, 2, 4, 3]; o = null; tag = 'span'; },
		() => { s = 'b'; xs = [1, 7]; os = [{ id: 1, t: 'q' }]; o = { id: 7, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={a} /><p>{s}|{a}</p>{#if a}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
