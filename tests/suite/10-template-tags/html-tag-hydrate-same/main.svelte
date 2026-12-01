<script>
	let markup = $state('<b>x</b>y');
</script>

<button onclick={() => (markup = '<i>z</i>')}>change</button>
<p>{@html markup}</p>
