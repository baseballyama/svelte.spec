<script>
	let n = $state(2);
	let d = $derived(n * 2);
	let e = $derived.by(() => d + 1);
	let { a, b } = $derived({ a: n, b: e });
</script>

<p>{d} {e} {a} {b}</p>
