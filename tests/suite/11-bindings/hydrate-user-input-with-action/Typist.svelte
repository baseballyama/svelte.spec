<script>
	// a user who changes the server-rendered inputs before hydration reaches them
	const inputs = typeof document === 'undefined' ? [] : document.querySelectorAll('main input');
	if (inputs.length > 0) {
		inputs[0].value = 'typed';
		inputs[1].checked = true;
	}
</script>
