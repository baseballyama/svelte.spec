<script>
	let f;
	function handle(event) {
		console.log('self', event.target.tagName);
	}
	f = handle;
</script>

<div on:click|self={f}><button>inner</button></div>
