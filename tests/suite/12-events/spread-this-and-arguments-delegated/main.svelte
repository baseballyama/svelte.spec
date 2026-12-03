<script>
	function log(...args) {
		console.log(this?.nodeName, args.length, args[0]?.type);
	}
	const props = { onclick: log, oninput: log };
</script>

<button {...props}>x</button>
<svelte:element this="span" onclick={log}>y</svelte:element>
<input {...props} />
