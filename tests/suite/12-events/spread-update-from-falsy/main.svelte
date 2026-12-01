<script>
	let props = $state({ onping: 0 });
</script>

<p {...props}></p>
<button onclick={() => (props = { onping: () => console.log('ping') })}>set</button>
