<script>
	function f() {
		this.x = $state.eager({ n: 1 });
	}
	new f();
</script>
