<script>
	let a = $state(4);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 6, t: 'q' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 0; s = 'b'; f = true; os = [{ id: 9, t: 'n' }, { id: 6, t: 'q' }]; o = { id: 8, t: 'a' }; },
		() => { b = 0; s = 'q'; f = false; xs = [4, 3, 5, 2]; os = [{ id: 2, t: 'a' }, { id: 5, t: 'b' }]; o = { id: 4, t: 'cd' }; },
		() => { b = 7; xs = [5, 3, 2, 4]; os = [{ id: 2, t: 'a' }, { id: 9, t: 'n' }, { id: 5, t: 'b' }]; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}/{xs.length % 2 === 0}</span>{/snippet}<div>{@render row(xs.length, s + '!')}</div>{#if f}{@render row(a, 'z')}{/if}</output>
<button onclick={() => steps[step++]()}>next</button>
