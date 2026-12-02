<script>
	let a = $state(3);
	let b = $state(3);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([1, 4, 6]);
	let os = $state([{ id: 4, t: 'q' }, { id: 2, t: 'cd' }, { id: 3, t: 'a' }, { id: 6, t: 'a' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 4, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { a = 1; b = 2; xs = [1, 8, 4, 7, 6]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'q' }, { id: 2, t: 'b' }]; tag = 'div'; },
		() => { os = [{ id: 6, t: 'x y' }, { id: 2, t: 'q' }, { id: 4, t: 'cd' }, { id: 1, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div>{#if xs.length > 4}<i>{xs.length}</i>{:else if xs.length > 3}<em>e</em>{b % 3 > 3}{:else if b * 2 % 2 === 0}y z{a * 2}{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
