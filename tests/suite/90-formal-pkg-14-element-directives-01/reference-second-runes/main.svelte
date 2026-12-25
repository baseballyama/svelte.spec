<script>
	let act = () => {};
	const other = () => {
		act = other;
	};
</script>

<p use:other.act></p>
