<script>
	let a = $state(3);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([2, 6, 3, 1]);
	let os = $state([{ id: 1, t: 'q' }, { id: 6, t: 'a' }]);
	let o = $state(null);
	let tag = $state('b');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { f = false; xs = [7, 6, 1, 2, 3]; os = [{ id: 1, t: 'q' }, { id: 6, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 7, t: 'a' }; },
		() => { a = 4; s = 'b'; xs = [6, 7]; os = [{ id: 6, t: 'a' }, { id: 1, t: 'q' }]; o = { id: 9, t: 'a' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>{#if f}<p transition:fade_><span>{s + '!'}</span></p>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
