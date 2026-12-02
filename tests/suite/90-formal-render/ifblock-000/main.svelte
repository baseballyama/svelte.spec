<script>
	let a = $state(9);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([4, 6]);
	let os = $state([{ id: 5, t: 'a' }, { id: 6, t: 'a' }, { id: 4, t: 'x y' }, { id: 1, t: 'b' }]);
	let o = $state({ id: 4, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { b = 2; s = 'x y'; xs = [4]; os = [{ id: 5, t: 'x y' }, { id: 4, t: 'x y' }, { id: 6, t: 'cd' }, { id: 3, t: 'x y' }, { id: 2, t: 'b' }]; o = { id: 2, t: 'b' }; },
		() => { a = 2; s = 'cd'; xs = [7, 4]; os = [{ id: 3, t: 'cd' }, { id: 1, t: 'cd' }, { id: 2, t: 'a' }, { id: 6, t: 'b' }]; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#if !f}<b>{!f}</b>{:else}<em>e</em>{a * 2}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
