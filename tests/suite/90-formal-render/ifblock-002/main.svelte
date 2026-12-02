<script>
	let a = $state(2);
	let b = $state(1);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([5, 2, 6]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 3, t: 'cd' }]);
	let o = $state({ id: 8, t: 'cd' });
	let tag = $state('svg');
	const steps = [
		() => { a = 5; b = 3; os = [{ id: 9, t: 'n' }, { id: 4, t: 'cd' }]; tag = 'b'; },
		() => { a = 0; s = 'cd'; xs = [2, 5, 6]; os = [{ id: 9, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div>{#if b % 2 === 0}<div>x{s + '!'}</div>{:else}<div>{'k'}</div>{/if}</div></output>
<button onclick={() => steps[step++]()}>next</button>
