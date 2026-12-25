<script>
	// Changes the server-rendered inputs before hydration reaches them, as a user would.
	const boxes = document.querySelectorAll('main input');
	if (boxes.length) {
		boxes[0].checked = false;
		boxes[2].checked = false;
	}
</script>
