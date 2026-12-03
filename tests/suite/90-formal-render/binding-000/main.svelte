<script>
	let a = $state(0);
	let b = $state(6);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([5, 6, 3]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { s = null; xs = [7, 5, 8]; os = [{ id: 2, t: 'q' }, { id: 3, t: 'x y' }, { id: 1, t: 'b' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><input bind:value={s} /><input type="checkbox" bind:checked={a} /><p>{s}|{a}</p>{#if a}<b>{s + '!'}</b>{:else}<i>off</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
