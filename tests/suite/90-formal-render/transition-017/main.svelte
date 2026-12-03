<script>
	let a = $state(4);
	let b = $state(3);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([{ id: 3, t: 'b' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('div');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 2; b = 9; os = [{ id: 9, t: 'n' }, { id: 3, t: 'b' }, { id: 5, t: 'cd' }]; o = null; tag = null; },
		() => { b = 0; o = { id: 8, t: 'b' }; tag = 'div'; },
		() => { a = 8; b = 7; xs = [7, 8, 6]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'b' }]; },
		() => { a = 1; f = false; xs = [7]; os = []; o = { id: 8, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><div>{#if f}<p transition:fade_|global>{!f}</p>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
