<script>
	let a = $state(0);
	let b = $state(1);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([1, 5, 3, 6, 4]);
	let os = $state([{ id: 2, t: 'b' }, { id: 4, t: 'q' }, { id: 3, t: 'b' }, { id: 6, t: 'cd' }, { id: 5, t: 'a' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 9; b = 9; s = 'cd'; xs = [4, 1, 5, 3, 6]; os = [{ id: 2, t: 'cd' }, { id: 3, t: 'q' }, { id: 5, t: 'a' }, { id: 6, t: 'cd' }, { id: 4, t: 'q' }]; tag = 'b'; },
		() => { s = 'b'; xs = [4, 7]; os = [{ id: 2, t: 'x y' }, { id: 5, t: 'b' }, { id: 3, t: 'b' }, { id: 4, t: 'q' }, { id: 6, t: 'cd' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
