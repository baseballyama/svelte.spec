<script>
	let a = $state(2);
	let b = $state(0);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([{ id: 2, t: 'q' }, { id: 1, t: 'a' }]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { a = 6; s = 'b'; },
		() => { a = 3; b = 1; s = 'cd'; xs = [2, 7]; os = [{ id: 2, t: 'q' }, { id: 9, t: 'n' }]; },
		() => { b = 9; f = true; xs = [7, 2]; os = [{ id: 3, t: 'q' }, { id: 4, t: 'b' }]; },
		() => { b = 7; s = 'b'; xs = [7]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'a' }]; o = { id: 3, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div>{#if a + 3 > 6}{a}{:else}<section>{#each xs as x}<span>{x}</span>w{b % 3 > 4}{/each}</section>{/if}{#key b}<section>{#each xs as x}<span>{x}</span>{!f}{/each}</section>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
