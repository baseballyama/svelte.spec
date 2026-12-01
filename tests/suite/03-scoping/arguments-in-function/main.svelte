<script>
	function f() {
		return () => arguments.length;
	}
	const o = {
		m() {
			return arguments.length;
		}
	};
</script>

<button onclick={function () { console.log(arguments.length, f, o); }}>x</button>
