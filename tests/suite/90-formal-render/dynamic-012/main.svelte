<script>
	let a = $state(5);
	let b = $state(4);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([5]);
	let os = $state([{ id: 2, t: 'b' }, { id: 5, t: 'cd' }, { id: 4, t: 'q' }]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { f = true; o = { id: 8, t: 'q' }; },
		() => { os = [{ id: 2, t: 'b' }, { id: 5, t: 'a' }]; tag = 'b'; },
		() => { a = 7; xs = [7, 5]; os = [{ id: 5, t: 'a' }, { id: 2, t: 'b' }, { id: 9, t: 'n' }]; },
		() => { s = 'cd'; xs = [7]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'b' }, { id: 5, t: 'a' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div><svelte:element this={tag} data-a={a} class:on={f}>x{xs.length > 4}</svelte:element></div></output>
<button onclick={() => steps[step++]()}>next</button>
