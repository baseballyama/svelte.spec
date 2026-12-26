<script>
	function remove() {
		delete $$restProps.b;
	}
</script>

<p>{JSON.stringify($$restProps)} {$$restProps.b}</p>
<button on:click={remove}>delete</button>
