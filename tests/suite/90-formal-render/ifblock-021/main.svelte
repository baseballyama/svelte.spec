<script>
	let a = $state(5);
	let b = $state(1);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([4, 3, 6, 2]);
	let os = $state([{ id: 6, t: 'q' }, { id: 1, t: 'b' }, { id: 2, t: 'cd' }, { id: 5, t: 'x y' }, { id: 4, t: 'a' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { b = 4; f = true; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }, { id: 1, t: 'q' }]; o = { id: 4, t: 'cd' }; },
		() => { b = 1; xs = [4]; os = [{ id: 9, t: 'x y' }, { id: 6, t: 'x y' }]; o = { id: 4, t: 'a' }; },
		() => { a = 6; os = []; },
	];
	let step = 0;
</script>

<output><div>{#if xs.length}<i>{s}</i>{:else if a * 2}<em>e</em>{b % 3}{:else if xs.length}<em>e</em>{b * 2}{:else}<div data-v={'m n'}>w{!f}</div>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
