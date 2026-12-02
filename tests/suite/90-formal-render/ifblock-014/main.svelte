<script>
	let a = $state(9);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([2, 6, 3, 1]);
	let os = $state([{ id: 4, t: 'q' }, { id: 6, t: 'x y' }, { id: 2, t: 'b' }, { id: 1, t: 'cd' }, { id: 3, t: 'a' }]);
	let o = $state({ id: 2, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { a = 6; xs = [7, 2, 8, 6, 1, 3]; os = [{ id: 4, t: 'b' }, { id: 1, t: 'a' }, { id: 3, t: 'b' }, { id: 6, t: 'a' }, { id: 2, t: 'x y' }]; o = { id: 8, t: 'cd' }; },
		() => { a = 5; b = 9; f = true; xs = [8, 7, 6, 2]; },
	];
	let step = 0;
</script>

<output><div>{#if !f}{xs.length % 2 === 0}{:else if b * 2 > 3}<div><i>{a}</i></div>{:else if f}<div data-v={a + 1 % 2 === 0}><div data-v={a > 5}>y z{'z'}</div></div>{:else}{f}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
