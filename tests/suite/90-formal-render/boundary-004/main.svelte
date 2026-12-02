<script>
	let a = $state(3);
	let b = $state(1);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([2, 1, 4, 3]);
	let os = $state([{ id: 3, t: 'a' }, { id: 2, t: 'cd' }, { id: 4, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 4; b = 3; xs = [6, 4, 2, 5]; tag = 'section'; },
		() => { a = 7; s = 'a'; xs = [4, 6, 2]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
