<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	let o = $state(initial({ a: 2, b: ['q'] }));
	const steps = [
		() => { n = 2; },
		() => { o = { a: 5, b: ['r'] }; },
	];
	let step = 0;
</script>

<section><svelte:boundary>{let { a, b: [c] } = $state(o), s = $state(a + n)}{const [k, l = k + 1] = [n * 10], m = l + s}{const { d } = $derived({ d: s + n + k })}{@const { e } = { e: k + m + n }}<p>{a}|{c}|{s}|{k}|{l}|{m}|{d}|{e}</p></svelte:boundary></section>
<button onclick={() => steps[step++]()}>next</button>
