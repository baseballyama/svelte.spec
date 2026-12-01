<script>
	// Simulates a user who checked a server-unchecked checkbox before hydration reached it.
	const box = document.querySelector('main input[value=b]');
	if (box) box.checked = true;
</script>
