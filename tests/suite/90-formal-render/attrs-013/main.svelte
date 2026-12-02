<script>
	let a = $state(1);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 2; b = 4; s = 'cd'; xs = [6, 2, 1, 4, 5]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'q' }]; tag = 'span'; },
		() => { b = 7; s = 'a'; f = true; xs = [6, 8, 7, 2]; os = [{ id: 9, t: 'a' }]; o = { id: 7, t: 'a' }; },
		() => { b = 6; xs = [7, 6]; os = [{ id: 4, t: 'b' }, { id: 5, t: 'cd' }]; tag = 'b'; },
		() => { s = 'b'; xs = [8, 7, 6]; os = [{ id: 4, t: 'b' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div data-q="{b % 3 > 4 ? 'big' : 'small'}" aria-label="n{b % 3}-{'m n'}">x{'z'}</div></output>
<button onclick={() => steps[step++]()}>next</button>
