<script>
	let act = () => {};
	const other = () => {
		act = other;
	};
</script>

<p use:act.b.c></p>
