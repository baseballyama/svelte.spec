<script>
	let a = true;
	let b = true;
	let c = true;
	let d = true;
	function f() {
		a = b = c = d = false;
	}
	f();
</script>

<p class:a class:b={b} class:c|m></p>
