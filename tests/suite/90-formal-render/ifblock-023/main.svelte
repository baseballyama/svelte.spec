<script>
	let a = $state(2);
	let b = $state(5);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([3, 2, 6, 5, 4]);
	let os = $state([{ id: 3, t: 'a' }, { id: 5, t: 'cd' }]);
	let o = $state({ id: 1, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { a = 7; s = 'b'; xs = [5, 7, 4, 2, 6, 3, 8]; o = { id: 6, t: 'a' }; tag = null; },
		() => { a = 9; s = 'cd'; xs = [3, 2, 6, 5]; os = [{ id: 3, t: 'a' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{#if a + 3}<div data-v={!f}><div data-v={b + 1 % 2 === 0}>{s + '!'}</div></div>{:else if a + 1 > 2}y z{!f}{:else if !f}<i>{xs.length}</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
