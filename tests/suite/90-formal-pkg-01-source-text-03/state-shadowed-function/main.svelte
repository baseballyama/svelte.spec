<script module>
	let s = $state(1);
	export { s };
</script>

<script>
	function f() {
		let s = 1;
		return () => s++;
	}
</script>

<p>text</p>
