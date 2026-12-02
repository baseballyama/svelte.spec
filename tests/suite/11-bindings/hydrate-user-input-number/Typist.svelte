<script>
	// Simulates a user who changed the server-rendered input before hydration reached it.
	const input = document.querySelector('main input[type=number]');
	if (input) input.value = '1';
</script>
