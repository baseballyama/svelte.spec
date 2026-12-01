<script>
	let n = $state(0);
	$effect(() => {
		$effect.pre(() => {
			n;
		});
	});
	$effect.pre(() => {});
	{
		$effect(() => {});
	}
	function f() {
		$effect(() => {});
	}
	console.log(f);
</script>
