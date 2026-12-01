<script>
	function* count(start) {
		let i = start;
		while (true) yield i++;
	}
	function* three(start) {
		yield start;
		yield start + 1;
		yield start + 2;
	}
	let offset = $state(1);
	let [a, b, c] = $derived(count(offset));
	let [first, ...rest] = $derived(three(offset));
</script>

<button onclick={() => offset++}>inc</button>
<p>{a} {b} {c} {first} {rest.join(',')}</p>
