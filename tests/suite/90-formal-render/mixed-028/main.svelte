<script>
	let a = $state(2);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([6, 2]);
	let os = $state([{ id: 1, t: 'b' }, { id: 2, t: 'b' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 6, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { a = 3; b = 9; xs = [7, 6]; os = [{ id: 3, t: 'q' }, { id: 2, t: 'b' }]; o = { id: 5, t: 'cd' }; tag = 'span'; },
		() => { a = 0; s = 'a'; os = [{ id: 3, t: 'a' }]; o = { id: 8, t: 'cd' }; tag = 'svg'; },
		() => { b = 7; s = 'b'; xs = [7]; os = [{ id: 3, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 6, t: 'a' }; },
		() => { a = 5; f = false; os = []; },
	];
	let step = 0;
</script>

<output><div>{#key b}<div data-s={s + '!'}><span>{f}</span></div>{/key}{#if f}<div data-s={s}><b>{xs.length % 2 === 0}</b></div>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
