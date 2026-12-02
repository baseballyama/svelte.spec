<script>
	let n = 0;
	const get = () => n;
	function inc() {
		n++;
	}
</script>

<p>{get()}</p>
<button on:click={inc}>inc</button>
