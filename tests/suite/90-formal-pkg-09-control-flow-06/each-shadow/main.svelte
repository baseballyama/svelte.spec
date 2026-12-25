<script>
	const J = (v) => JSON.stringify(v);
	let items = $state([{ n: 'inner' }, { n: 'other', m: 1, k: 2 }]);
	let n = $state('outer');
	let z = $state('z');
	const steps = [
		() => { n = 'changed'; },
		() => { z = 'z2'; },
		() => { items[1].m = undefined; },
	];
	let step = 0;
</script>

<output>{#each items as { n, m = (console.log(0), n), k: o = (console.log(1), z) }}<p>{n}|{m}|{o}|{z}</p>{/each}</output>
<button onclick={() => steps[step++]()}>next</button>
