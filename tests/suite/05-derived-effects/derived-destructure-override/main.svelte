<script>
	let n = $state(1);
	let { a, b } = $derived({ a: n, b: n * 10 });
</script>

<button onclick={() => (a = 99)}>assign</button>
<button onclick={() => n++}>inc</button>
<output>{a} {b}</output>
