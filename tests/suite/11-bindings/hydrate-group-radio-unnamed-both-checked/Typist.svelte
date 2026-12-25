<script>
	// Simulates a user who checked the second server-rendered radio button before hydration reached it.
	const inputs = document.querySelectorAll('main input[type=radio]');
	if (inputs.length) inputs[1].checked = true;
</script>
