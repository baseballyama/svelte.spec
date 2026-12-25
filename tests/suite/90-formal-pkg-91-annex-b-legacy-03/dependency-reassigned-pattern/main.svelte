<script module>
	let a = 0;
</script>

<script>
	let x;
	$: x = a;
	function f() {
		[{ a }] = [{ a: 1 }];
	}
</script>

<button on:click={f}>{x}</button>
