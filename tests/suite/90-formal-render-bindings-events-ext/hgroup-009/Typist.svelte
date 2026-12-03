<script>
	// a user who toggles some server-rendered members before hydration reaches them; on the client
	// the members do not exist yet
	const toggled = [false,false,false,true];
	if (typeof document !== 'undefined') {
		const inputs = document.querySelectorAll('main input');
		toggled.forEach((t, i) => {
			if (t && inputs[i]) inputs[i].checked = !inputs[i].checked;
		});
	}
</script>
