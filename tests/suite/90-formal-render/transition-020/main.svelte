<script>
	let a = $state(0);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([2, 6, 5]);
	let os = $state([{ id: 4, t: 'a' }, { id: 2, t: 'cd' }, { id: 6, t: 'a' }]);
	let o = $state({ id: 2, t: 'b' });
	let tag = $state('b');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { s = 'q'; xs = [6, 2, 5]; os = [{ id: 5, t: 'cd' }]; },
		() => { a = 9; s = 'cd'; xs = [5, 2, 7, 6]; os = [{ id: 5, t: 'b' }]; o = { id: 5, t: 'x y' }; },
		() => { b = 0; f = false; xs = [5, 7, 6, 2]; o = { id: 9, t: 'b' }; tag = 'div'; },
		() => { a = 4; b = 7; f = true; xs = [7, 5]; os = [{ id: 3, t: 'x y' }]; o = null; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#if f}<p transition:fade_><b>{b}</b></p>{:else}<span transition:fade_|global>alt</span>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
