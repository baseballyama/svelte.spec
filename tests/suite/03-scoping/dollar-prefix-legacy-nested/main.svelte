<script>
	function g() {
		let $x = 1;
		function $f() {}
		class $C {}
		return [$x, $f, $C];
	}
</script>

<p>{g().length}</p>
