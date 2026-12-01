<script>
	let el;
	let n = $state(1);
	console.log('init');
	$effect(() => {
		console.log('effect', el.textContent, document.body.contains(el));
	});
</script>

<p bind:this={el}>{n}</p>
