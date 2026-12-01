<script>
	function side(v) {
		console.log('evaluated', v);
		return v;
	}
	const lib = {
		get action() {
			console.log('action reference evaluated');
			return () => console.log('action called');
		}
	};
</script>

<div use:lib.action={side(1)}>content</div>
