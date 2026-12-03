<script>
	let foo = 1;
	let bar, baz, qux;
	$: {
		qux = bar + baz;
	}
	$: {
		bar = foo;
		baz = foo * 10;
	}
</script>

<p>{qux}</p>
<button on:click={() => foo++}>x</button>
