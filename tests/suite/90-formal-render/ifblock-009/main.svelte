<script>
	let a = $state(4);
	let b = $state(8);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([4, 6, 2, 1, 3]);
	let os = $state([{ id: 2, t: 'b' }, { id: 6, t: 'x y' }, { id: 3, t: 'a' }, { id: 4, t: 'a' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { a = 7; f = true; xs = [6, 7, 2, 4]; os = [{ id: 2, t: 'b' }]; tag = null; },
		() => { a = 5; b = 7; xs = [7, 6]; os = [{ id: 2, t: 'x y' }, { id: 5, t: 'q' }]; },
		() => { a = 0; b = 2; s = 'b'; f = false; os = [{ id: 4, t: 'b' }]; o = { id: 1, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div>{#if a * 2}{a * 2}{:else if f}{b}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
