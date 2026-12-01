<script>
	let props = $state({ onping: 0 });
</script>

<p {...props}></p>
<button onclick={() => (props = { onping: null })}>clear</button>
