<script>
	let a = $state(8);
	let b = $state(6);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { b = 7; os = [{ id: 6, t: 'cd' }, { id: 3, t: 'b' }, { id: 4, t: 'q' }]; o = { id: 1, t: 'x y' }; },
		() => { a = 5; s = 'x y'; xs = [5, 6, 2, 3]; o = { id: 5, t: 'a' }; },
		() => { b = 8; s = 'cd'; f = false; xs = [5, 6, 7]; os = [{ id: 6, t: 'cd' }, { id: 3, t: 'b' }, { id: 4, t: 'cd' }]; o = { id: 8, t: 'a' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#key b}{#if f}x{b > 4}{:else}{xs.length}{/if}{/key}<b>{s}</b></div></output>
<button onclick={() => steps[step++]()}>next</button>
