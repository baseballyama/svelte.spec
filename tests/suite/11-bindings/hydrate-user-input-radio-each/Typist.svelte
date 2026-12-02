<script>
	// Simulates a user who changed the server-rendered radio buttons before hydration reached them.
	const inputs = document.querySelectorAll('main input[type=radio]');
	if (inputs.length) inputs[1].checked = true;
</script>
