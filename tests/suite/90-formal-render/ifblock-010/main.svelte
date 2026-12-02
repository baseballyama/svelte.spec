<script>
	let a = $state(2);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { a = 7; s = 'q'; xs = [4]; o = { id: 2, t: 'cd' }; },
		() => { b = 4; xs = [4, 8, 7]; os = [{ id: 4, t: 'q' }, { id: 6, t: 'x y' }, { id: 2, t: 'q' }, { id: 1, t: 'b' }, { id: 3, t: 'a' }]; o = { id: 7, t: 'cd' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>{#if xs.length > 2}<i>{!f}</i>{:else if a + 1}<em>e</em>{s}{:else}<div data-v={a}><div data-v={b * 2}><i>{f}</i></div></div>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
