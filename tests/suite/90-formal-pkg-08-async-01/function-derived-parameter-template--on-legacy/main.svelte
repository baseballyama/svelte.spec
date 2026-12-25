<script>
	const p = Promise.resolve(1);
	
</script>

<p title={typeof (async ($derived) => $derived(await p))}>x</p>
