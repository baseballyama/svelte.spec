<script>
	let x = 0, y;
	$: y = x;
</script>

<button onclick={async () => await x}>a</button>
