<script>
	let count = 0;
	const double = () => count * 2;
	$: doubled = double();
</script>

<button on:click={() => (count += 1)}>inc</button>
<p>{count} {doubled}</p>
