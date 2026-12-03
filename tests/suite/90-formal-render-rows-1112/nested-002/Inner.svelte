<script>
	const h = globalThis.__h;
</script>

<div onclick={h(3, 0)}>
	<div onclick={h(2, 0)}>
		<div onclick={h(1, 0)} data-target></div>
	</div>
</div>
