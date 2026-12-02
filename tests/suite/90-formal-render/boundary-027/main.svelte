<script>
	let a = $state(7);
	let b = $state(4);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { b = 1; s = 'cd'; os = [{ id: 3, t: 'a' }]; tag = 'b'; },
		() => { a = 2; b = 9; os = [{ id: 3, t: 'cd' }]; },
		() => { a = 6; b = 3; f = true; o = { id: 4, t: 'x y' }; tag = null; },
		() => { a = 5; os = [{ id: 9, t: 'n' }, { id: 3, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
