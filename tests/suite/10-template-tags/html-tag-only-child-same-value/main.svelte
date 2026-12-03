<script>
	let raw = $state('<p>does not change</p>');
</script>

<button onclick={() => (raw = '<p>does not change</p>')}>same</button>
<div>{@html raw}</div>
