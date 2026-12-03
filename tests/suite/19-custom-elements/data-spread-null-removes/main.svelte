<script>
	let attrs = $state({ s: 'x' });
</script>

<button onclick={() => (attrs = { s: null })}>clear</button>
<ce-t-spread-null {...attrs}></ce-t-spread-null>
