<script>
	const obj = { n: 0 };
	function inc() {
		obj.n += 1;
	}
</script>

<button on:click={inc}>{obj.n}</button>
