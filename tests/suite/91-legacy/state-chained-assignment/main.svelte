<script>
	let a = 0;
	let b = 0;
</script>

<button on:click={() => (a = b = 7)}>go</button>
<p>{a} {b}</p>
