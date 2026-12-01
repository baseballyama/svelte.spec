<script>
	let count = 0;
	$: console.log('reactive', count, document.querySelector('p')?.textContent);
</script>

<button on:click={() => (count += 1)}>inc</button>
<p>{count}</p>
