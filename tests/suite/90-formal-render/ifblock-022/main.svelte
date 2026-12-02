<script>
	let a = $state(9);
	let b = $state(5);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([5, 2]);
	let os = $state([{ id: 5, t: 'b' }, { id: 6, t: 'q' }, { id: 4, t: 'a' }, { id: 2, t: 'a' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state('span');
	const steps = [
		() => { a = 5; b = 1; xs = [5]; os = [{ id: 6, t: 'q' }, { id: 5, t: 'b' }]; },
		() => { xs = [5, 6]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'q' }]; o = { id: 1, t: 'a' }; tag = 'b'; },
		() => { a = 6; xs = [5]; os = [{ id: 9, t: 'n' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>{#if !f}<i>{a % 3 > 4 ? 'big' : 'small'}</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
