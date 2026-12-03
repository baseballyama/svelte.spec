<script>
	// a user who changes the server-rendered input before hydration reaches it; on the client the
	// input does not exist yet
	const input = typeof document === 'undefined' ? null : document.querySelector('main input');
	if (input) input.checked = !input.checked;
</script>
