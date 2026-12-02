<script>
	let a = $state(8);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([3]);
	let os = $state([{ id: 4, t: 'a' }, { id: 2, t: 'b' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 7; f = true; os = [{ id: 1, t: 'cd' }]; o = { id: 3, t: 'q' }; tag = 'svg'; },
		() => { a = 8; b = 9; o = { id: 4, t: 'q' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div><svelte:boundary>{#snippet failed(e)}<b>failed</b>{/snippet}<span>{o.t}:{a}</span></svelte:boundary></div></output>
<button onclick={() => steps[step++]()}>next</button>
