<script>
	function f() {
		let x = $state(0);
		x = 1;
		{
			return x;
		}
	}
</script>
<p>{f()}</p>
