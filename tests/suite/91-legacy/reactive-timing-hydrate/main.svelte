<script>
	let n = 0;
	$: console.log('reactive', n, document.querySelector('p')?.textContent ?? null);
</script>

<button on:click={() => n++}>inc</button>
<p>{n}</p>
