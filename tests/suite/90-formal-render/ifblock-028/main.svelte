<script>
	let a = $state(7);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4, 2, 3]);
	let os = $state([{ id: 1, t: 'b' }, { id: 4, t: 'x y' }, { id: 5, t: 'cd' }, { id: 2, t: 'x y' }]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { a = 4; s = 'a'; xs = [7, 4, 2, 8, 3]; os = [{ id: 2, t: 'q' }, { id: 4, t: 'q' }, { id: 5, t: 'cd' }, { id: 3, t: 'x y' }, { id: 1, t: 'q' }]; o = { id: 1, t: 'x y' }; tag = 'svg'; },
		() => { b = 5; s = 'q'; xs = [7]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'q' }, { id: 5, t: 'b' }, { id: 2, t: 'q' }]; tag = 'span'; },
		() => { a = 7; b = 2; s = 'cd'; os = [{ id: 5, t: 'x y' }, { id: 4, t: 'a' }, { id: 9, t: 'n' }]; o = null; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div>{#if !f}<div data-v={xs.length}>{'k'}</div>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
