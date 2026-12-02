<script>
	let a = $state(1);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([4, 1, 2, 6]);
	let os = $state([{ id: 6, t: 'cd' }]);
	let o = $state({ id: 7, t: 'x y' });
	let tag = $state('section');
	const steps = [
		() => { a = 5; s = 'x y'; xs = [7, 8, 4]; os = [{ id: 4, t: 'b' }]; },
		() => { a = 8; b = 9; s = 'cd'; xs = [7, 8]; os = [{ id: 4, t: 'x y' }]; o = { id: 1, t: 'x y' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div>{#if f}{s + '!'}{:else}<div data-v={b * 2}>x{a % 3}</div>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
