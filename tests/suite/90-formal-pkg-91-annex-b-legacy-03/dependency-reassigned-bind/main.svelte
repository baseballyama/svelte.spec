<script module>
	let a = 0;
</script>

<script>
	let x;
	$: x = a;
</script>

<input bind:value={a} />{x}
