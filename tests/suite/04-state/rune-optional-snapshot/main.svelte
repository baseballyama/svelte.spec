<script>
	let o = $state({ a: 1 });
	let s = $state.snapshot?.(o);
	o.a = 2;
</script>

<p>{s.a} {o.a}</p>
