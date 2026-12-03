<script>
	let a = $state(2);
	let b = $state(1);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([4]);
	let os = $state([{ id: 4, t: 'b' }, { id: 3, t: 'q' }, { id: 1, t: 'cd' }, { id: 5, t: 'b' }, { id: 2, t: 'q' }]);
	let o = $state(null);
	let tag = $state('span');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 0; b = 9; s = 'q'; xs = [8, 4, 7]; os = [{ id: 3, t: 'a' }, { id: 5, t: 'cd' }, { id: 1, t: 'b' }, { id: 9, t: 'n' }, { id: 4, t: 'b' }]; o = { id: 7, t: 'b' }; tag = 'section'; },
		() => { a = 7; b = 8; s = 'cd'; f = true; os = [{ id: 2, t: 'a' }, { id: 5, t: 'a' }, { id: 4, t: 'q' }, { id: 3, t: 'cd' }, { id: 1, t: 'x y' }]; o = { id: 9, t: 'x y' }; tag = 'svg'; },
		() => { s = 'b'; os = [{ id: 6, t: 'x y' }, { id: 3, t: 'b' }, { id: 5, t: 'a' }]; o = { id: 6, t: 'cd' }; },
		() => { s = 'cd'; os = [{ id: 3, t: 'q' }, { id: 6, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 2, t: 'cd' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>{#if f}<p transition:fade_>x{b % 3}</p>{:else}<span transition:fade_|global>alt</span>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
