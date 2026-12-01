<script>
	function handle(event) {
		console.log(event.type, this.tagName, event.currentTarget === this);
	}
</script>

<button on:click={handle}>x</button>
