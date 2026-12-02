<script>
	let a = $state(3);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([2, 3, 5, 4]);
	let os = $state([{ id: 4, t: 'b' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { b = 5; f = true; xs = [2]; os = [{ id: 4, t: 'cd' }, { id: 9, t: 'n' }]; },
		() => { a = 8; f = false; xs = [2, 7, 8]; os = [{ id: 4, t: 'a' }, { id: 9, t: 'cd' }]; },
		() => { a = 3; xs = [7, 8, 2]; tag = 'b'; },
		() => { a = 9; b = 1; xs = [2, 8, 7]; os = [{ id: 4, t: 'cd' }, { id: 9, t: 'q' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{xs.length}</span>{/snippet}<div>{@render row(b + 2, s + '!')}</div><div>{@render row(a * 2, 'k')}</div></output>
<button onclick={() => steps[step++]()}>next</button>
