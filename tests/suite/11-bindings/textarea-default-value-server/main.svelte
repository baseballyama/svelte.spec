<script>
	let a = $state();
	let b = $state('given');
</script>

<textarea bind:value={a} defaultValue="fallback"></textarea>
<textarea bind:value={b} defaultValue="fallback"></textarea>
