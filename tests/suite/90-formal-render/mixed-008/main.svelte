<script>
	let a = $state(2);
	let b = $state(1);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 3, t: 'x y' }, { id: 6, t: 'b' }, { id: 4, t: 'b' }]);
	let o = $state({ id: 4, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { a = 8; b = 0; s = 'b'; os = [{ id: 3, t: 'b' }, { id: 4, t: 'x y' }]; },
		() => { a = 2; b = 7; s = 'q'; os = []; },
		() => { a = 1; b = 6; s = 'b'; os = [{ id: 4, t: 'a' }, { id: 6, t: 'a' }, { id: 3, t: 'q' }, { id: 5, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div><section>{#each xs as x}<span>{x}</span>{#if a % 3 > 5}w{a + 3}{:else}<span>{b}</span>{/if}{/each}</section><section>{#each xs as x}<span>{x}</span>{#if !f}y z{s}{/if}{/each}</section></div></output>
<button onclick={() => steps[step++]()}>next</button>
