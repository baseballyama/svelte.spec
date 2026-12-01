<script>
	let n = $state(1);
	let { a, b: { c }, d = 'default', ...rest } = $derived({ a: n, b: { c: n * 2 }, e: n * 3 });
</script>

<button onclick={() => n++}>inc</button>
<output>{a} {c} {d} {JSON.stringify(rest)}</output>
