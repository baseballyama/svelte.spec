<script>
	let a = $state(4);
	let b = $state(7);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([{ id: 4, t: 'b' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('section');
	const steps = [
		() => { s = 'b'; xs = [7, 8, 6]; os = [{ id: 4, t: 'cd' }, { id: 9, t: 'n' }]; },
		() => { a = 5; o = { id: 4, t: 'b' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}><div data-v={a % 2 === 0}>w{'m n'}</div></svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
