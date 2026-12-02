<script>
	let a = $state(5);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'q' }, { id: 1, t: 'b' }, { id: 5, t: 'b' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { a = 4; s = 'q'; xs = [1, 4, 6, 2]; os = [{ id: 1, t: 'cd' }, { id: 5, t: 'b' }, { id: 2, t: 'cd' }]; o = { id: 3, t: 'q' }; },
		() => { a = 5; b = 1; s = 'a'; xs = [1]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'cd' }]; o = { id: 1, t: 'cd' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>{#if b + 2}{a * 2 > 2}{:else if f}<b>{f}</b>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
