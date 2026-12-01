<script>
	let props = $props();
	console.log('symbols', Object.getOwnPropertySymbols(props).length);
</script>

<p {...props}></p>
