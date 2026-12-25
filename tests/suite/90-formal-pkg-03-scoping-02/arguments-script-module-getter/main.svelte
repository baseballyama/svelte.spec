<script module>
	const o = {
		get g() {
			return arguments;
		},
		set g(v) {
			console.log(arguments);
		}
	};
</script>
