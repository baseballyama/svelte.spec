<script>
	let a = $state(0);
	let b = $state(1);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([5, 2]);
	let os = $state([{ id: 1, t: 'b' }]);
	let o = $state({ id: 2, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { b = 4; xs = [8, 7, 5]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'b' }]; tag = 'section'; },
		() => { a = 6; s = 'x y'; xs = [8, 7]; os = [{ id: 4, t: 'a' }]; o = { id: 1, t: 'x y' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div>{#if b}<b>{a % 3 % 2 === 0}</b>{:else if f}<div data-v={a}>x{b % 3 % 2 === 0}</div>{:else if xs.length}<div>w{a + 1 % 2 === 0}</div>{:else}{b * 2 % 2 === 0}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
