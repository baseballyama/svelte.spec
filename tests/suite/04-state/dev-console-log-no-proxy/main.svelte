<script>
	const data = $state({ a: 1 });
	const raw = $state.raw({ b: 1 });
</script>

<button onclick={() => console.log(data.a, raw, $state.snapshot(data))}>log</button>
