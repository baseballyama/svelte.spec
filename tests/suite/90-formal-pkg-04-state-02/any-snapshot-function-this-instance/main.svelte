<script>
	function f() {
		this.x = $state.snapshot({ n: 1 });
	}
	new f();
</script>
