<script>
	const none = null;
	const nothing = undefined;
	const lib = {};
</script>

<div use:none></div>
<div use:nothing={1}></div>
<div use:lib.missing></div>
