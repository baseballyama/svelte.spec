<script>
	let n = $state(0);
	let el;
	$effect.pre(() => {
		console.log('pre', n, el?.textContent);
	});
	$effect(() => {
		console.log('effect', n, el.textContent);
	});
</script>

<button onclick={() => n++}>inc</button>
<p bind:this={el}>{n}</p>
