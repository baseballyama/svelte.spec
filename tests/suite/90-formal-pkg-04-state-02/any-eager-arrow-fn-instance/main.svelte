<script>
	const f = () => {
		if (Math.random() > 0.5) {
			const x = $state.eager({ n: 1 });
		}
	};
	f();
</script>
