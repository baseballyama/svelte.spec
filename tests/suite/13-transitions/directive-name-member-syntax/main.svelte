<script>
	const t = { a: { b() { return {}; } } };
</script>

<div transition:t.a.b></div>
<div in:t?.a.b></div>
