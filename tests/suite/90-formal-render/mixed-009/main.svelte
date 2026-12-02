<script>
	let a = $state(9);
	let b = $state(0);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([3, 4, 1, 5]);
	let os = $state([{ id: 4, t: 'a' }, { id: 6, t: 'x y' }, { id: 1, t: 'cd' }, { id: 3, t: 'a' }]);
	let o = $state({ id: 5, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { a = 5; b = 4; xs = [4, 3, 1]; os = [{ id: 4, t: 'cd' }, { id: 6, t: 'x y' }, { id: 9, t: 'n' }]; tag = 'b'; },
		() => { a = 4; f = false; xs = [7, 4]; os = [{ id: 1, t: 'cd' }, { id: 5, t: 'x y' }, { id: 6, t: 'x y' }, { id: 3, t: 'x y' }]; o = { id: 1, t: 'cd' }; tag = 'svg'; },
		() => { xs = [7, 8]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'cd' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>{#key b}w{xs.length}{/key}{#if !f}x{b + 1}{:else}<em>e</em>{'m n'}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
