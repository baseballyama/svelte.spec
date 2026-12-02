<script>
	let a = $state(4);
	let b = $state(8);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([1]);
	let os = $state([{ id: 1, t: 'b' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { a = 7; s = 'cd'; os = [{ id: 9, t: 'n' }, { id: 1, t: 'b' }]; tag = 'section'; },
		() => { b = 7; s = 'b'; f = true; xs = [2]; os = [{ id: 1, t: 'b' }, { id: 9, t: 'a' }]; o = { id: 6, t: 'q' }; tag = null; },
		() => { a = 9; s = 'a'; f = false; os = [{ id: 9, t: 'n' }, { id: 1, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div>{#if b % 3 % 2 === 0}<em>e</em>{b * 2 % 2 === 0}{:else if !f}y z{a > 4}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
