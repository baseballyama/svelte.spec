<script>
	let a = $state(1);
	let b = $state(3);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([6, 5, 2, 3]);
	let os = $state([{ id: 4, t: 'a' }, { id: 2, t: 'b' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 2; xs = [5, 6, 3, 2]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'b' }]; o = { id: 9, t: 'b' }; },
		() => { a = 8; s = 'a'; f = true; xs = [5, 7]; o = { id: 5, t: 'a' }; tag = null; },
		() => { b = 6; s = 'b'; xs = [7, 5]; os = [{ id: 5, t: 'b' }, { id: 2, t: 'a' }, { id: 4, t: 'q' }]; },
		() => { xs = [7]; os = [{ id: 5, t: 'cd' }, { id: 2, t: 'a' }]; o = null; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{#if b % 3}<em>e</em>{b % 3 > 4}{:else if f}{xs.length}{:else if xs.length}<em>e</em>{a > 4 ? 'big' : 'small'}{:else}<em>e</em>{xs.length % 2 === 0}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
