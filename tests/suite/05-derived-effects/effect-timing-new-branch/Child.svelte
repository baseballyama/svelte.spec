<script>
	let el;
	$effect(() => {
		console.log('child effect', document.body.contains(el));
	});
</script>

<p bind:this={el}>child</p>
