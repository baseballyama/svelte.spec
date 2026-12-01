<script>
	let n = $state(0);
	function f() {
		$: console.log('label');
	}
	f();
</script>

<p>{n}</p>
