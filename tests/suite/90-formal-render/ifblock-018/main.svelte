<script>
	let a = $state(6);
	let b = $state(7);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { b = 1; xs = [5, 3, 1, 2]; os = [{ id: 4, t: 'cd' }, { id: 2, t: 'b' }, { id: 3, t: 'b' }, { id: 1, t: 'a' }]; tag = 'b'; },
		() => { xs = [2, 6, 4, 1]; os = [{ id: 4, t: 'cd' }, { id: 3, t: 'b' }, { id: 2, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 9, t: 'q' }; tag = 'div'; },
		() => { a = 5; s = 'cd'; xs = [2]; os = [{ id: 1, t: 'b' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{#if b + 3 > 5}y z{s}{:else if !f}<em>e</em>{s}{:else if b % 3 % 2 === 0}<div>x{'z'}</div>{:else}<b>{s}</b>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
