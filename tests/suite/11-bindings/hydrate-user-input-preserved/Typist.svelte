<script>
	// Simulates a user who changed the server-rendered inputs before hydration reached them.
	const text = document.querySelector('main input[type=text]');
	const box = document.querySelector('main input[type=checkbox]');
	const radio = document.querySelector('main input[type=radio][value=b]');
	if (text) text.value = 'typed';
	if (box) box.checked = true;
	if (radio) radio.checked = true;
</script>
