<script>
	let a = $state(4);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([2, 4, 6, 1, 5]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 6, t: 'x y' }, { id: 4, t: 'x y' }, { id: 2, t: 'a' }]);
	let o = $state({ id: 4, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { a = 8; s = 'x y'; xs = [4, 2]; os = [{ id: 1, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 7, t: 'q' }; tag = 'section'; },
		() => { b = 6; s = 'b'; f = false; xs = [2, 7, 4, 8]; os = [{ id: 9, t: 'q' }, { id: 1, t: 'q' }]; o = { id: 6, t: 'b' }; },
		() => { a = 1; b = 5; s = 'cd'; xs = [7, 8, 2]; os = [{ id: 9, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div>{#if f}<i>{b * 2 > 4 ? 'big' : 'small'}</i>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
