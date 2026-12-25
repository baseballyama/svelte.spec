<script module>
	let x = 0;
	$: x = 1;
	function f() {
		$: x = 2;
	}
</script>

<p>text</p>
