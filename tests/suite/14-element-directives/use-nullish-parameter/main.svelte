<script>
	const none = null;
	const lib = {};
	function side(label) {
		console.log('parameter', label);
		return label;
	}
</script>

<div use:none={side('null')}></div>
<div use:lib.missing={side('missing')}></div>
<div use:lib?.missing={side('optional')}></div>
