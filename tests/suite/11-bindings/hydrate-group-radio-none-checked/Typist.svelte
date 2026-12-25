<script>
	// Changes the server-rendered inputs before hydration reaches them, as a script could.
	const boxes = document.querySelectorAll('main input');
	if (boxes.length) {
		boxes[0].checked = false;
	}
</script>
