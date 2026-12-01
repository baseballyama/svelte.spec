<script>
	let a = 0;
	function f() {
		$: a = 1;
	}
	{
		$: console.log(a);
	}
</script>

{a}{f}
