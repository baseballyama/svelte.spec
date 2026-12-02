<script>
	let a = $state(2);
	let b = $state(8);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([6, 2, 1, 5]);
	let os = $state([{ id: 5, t: 'b' }, { id: 3, t: 'q' }, { id: 2, t: 'a' }, { id: 6, t: 'a' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { xs = [7, 8, 2, 6]; os = [{ id: 5, t: 'b' }, { id: 9, t: 'n' }]; },
		() => { a = 8; b = 9; os = [{ id: 9, t: 'q' }, { id: 5, t: 'b' }]; o = { id: 3, t: 'x y' }; },
		() => { a = 4; xs = [7, 8]; os = [{ id: 9, t: 'cd' }, { id: 5, t: 'b' }]; o = null; },
	];
	let step = 0;
</script>

<output><div>{#if a + 3 > 4}<div data-v={s}><div>x{xs.length % 2 === 0}</div></div>{:else if !f}<em>e</em>{b % 3}{:else if f}<i>{'z'}</i>{:else}{b % 3 > 4 ? 'big' : 'small'}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
