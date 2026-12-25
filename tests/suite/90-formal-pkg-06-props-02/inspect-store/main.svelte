<script>
	const inspect = { subscribe: (f) => (f(() => 1), () => {}) };
	const v = $inspect();
</script>
