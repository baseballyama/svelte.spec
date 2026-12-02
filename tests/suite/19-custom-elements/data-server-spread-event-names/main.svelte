<script>
	const userdata = {
		ONCLICK: 'alert(document.cookie)',
		onMouseOver: 'alert("XSS")',
		fooBar: 'kept'
	};
</script>

<ce-t-server-events {...userdata}></ce-t-server-events>
