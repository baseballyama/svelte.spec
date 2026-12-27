<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	let o = $state(initial({ x: 1, k1: {}, k2: { y: 'K' }, z: 'Z' }));
	let xs = $state(initial(['p', 'q']));
	const steps = [
		() => { n = 2; },
		() => { xs = ['p', 'q', 's', 't', 'u']; },
		() => { o = { x: 0, k2: { y: null }, z: 'Y' }; n = 2; },
	];
	let step = 0;
</script>

<section>{#if n}<p>{a}|{b}|{c}|{d}|{e}|{f}</p>{@const { x: a, ['k' + n]: { y: b = a + 1 }, ...r } = o}{@const [c, , d = c + n, ...[e]] = xs}{@const { length: f } = xs}<p>{r.z}{r.x}</p>{/if}</section>
<button onclick={() => steps[step++]()}>next</button>
