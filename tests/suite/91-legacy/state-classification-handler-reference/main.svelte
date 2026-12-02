<script>
	let n = 0;
	const get = () => n;
</script>

<p>{get()}</p>
<button on:click={() => n++}>inc</button>
