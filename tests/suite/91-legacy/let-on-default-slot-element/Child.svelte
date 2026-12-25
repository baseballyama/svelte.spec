<script>
	let n = 1;
</script>

<div><slot v={n} /></div>
<button on:click={() => (n += 1)}>+1</button>
