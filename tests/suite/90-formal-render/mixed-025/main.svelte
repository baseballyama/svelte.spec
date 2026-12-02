<script>
	let a = $state(0);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([3, 1]);
	let os = $state([{ id: 5, t: 'q' }, { id: 3, t: 'q' }, { id: 1, t: 'x y' }, { id: 4, t: 'a' }]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { b = 9; s = 'b'; xs = [8, 3, 7]; o = { id: 4, t: 'a' }; tag = 'svg'; },
		() => { s = 'q'; xs = [7, 8, 3]; os = [{ id: 3, t: 'q' }, { id: 4, t: 'b' }, { id: 5, t: 'q' }, { id: 9, t: 'n' }, { id: 1, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div>{#if xs.length > 6}<em>e</em>{a % 3 > 4 ? 'big' : 'small'}{/if}{#key b}{#if f}{b % 3}{:else}y z{s + '!'}{/if}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
