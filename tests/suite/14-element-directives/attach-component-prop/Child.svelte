<script>
	let props = $props();
	const symbols = Object.getOwnPropertySymbols(props);
	console.log(Object.keys(props), symbols.length, new Set(symbols).size, symbols.every((s) => typeof s === 'symbol'));
</script>

<p></p>
