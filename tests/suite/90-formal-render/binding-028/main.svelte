<script>
	let a = $state(7);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([1, 5]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 5, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { a = 3; b = 0; s = 'q'; xs = [1, 5, 7, 8]; os = [{ id: 1, t: 'b' }, { id: 4, t: 'x y' }]; o = { id: 1, t: 'q' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={a} /><p>{s}|{a}</p>{#if a}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
