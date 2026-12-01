<script>
	let n = $state(1);
	let el;
	$effect(() => {
		console.log(n, el.textContent);
	});
</script>

<button onclick={() => n++}>inc</button>
<p bind:this={el}>{n}</p>
