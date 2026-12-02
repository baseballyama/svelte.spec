<script>
	let a = $state(5);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([5, 2, 3, 4, 6]);
	let os = $state([{ id: 4, t: 'q' }]);
	let o = $state({ id: 4, t: 'cd' });
	let tag = $state('section');
	const steps = [
		() => { b = 5; f = false; xs = [4, 2, 5, 3, 7]; os = [{ id: 4, t: 'b' }]; o = { id: 5, t: 'cd' }; },
		() => { b = 0; s = 'a'; xs = [4, 7]; o = { id: 9, t: 'b' }; },
		() => { b = 1; xs = [7, 4]; os = [{ id: 6, t: 'a' }, { id: 2, t: 'cd' }, { id: 5, t: 'cd' }]; },
		() => { a = 6; xs = [8, 7, 4]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 2, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div><section>{#each xs as x (x)}<span>{x}</span><em>e</em>{a % 3 % 2 === 0}{/each}</section>{#if f}{xs.length > 4 ? 'big' : 'small'}{:else}<div data-v={s + '!'}><span>{'z'}</span></div>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
