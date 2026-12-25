<script>
	function f() {
		return 'old';
	}

	function change() {
		f = () => 'new';
	}

	export { f, change };
</script>
