<script>
	let { a, b: [c] } = $state({ a: { n: 1 }, b: [10] });
</script>

<button onclick={() => a.n++}>{a.n}</button>
<button onclick={() => c++}>{c}</button>
