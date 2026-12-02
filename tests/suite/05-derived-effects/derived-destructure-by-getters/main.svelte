<script>
	function get_values() {
		let a = $state(0);
		let b = $state(0);
		return {
			get a() {
				return a;
			},
			get b() {
				return b;
			},
			increment() {
				a++;
				b++;
			}
		};
	}

	let count = $state(0);
	let fn = () => ({ n: count });
	let { n } = $derived.by(fn);
	const { a, b, increment } = $derived(get_values());
</script>

<button onclick={() => (count += 1)}>clicks: {n}</button>
<button onclick={increment}>{a} {b}</button>
