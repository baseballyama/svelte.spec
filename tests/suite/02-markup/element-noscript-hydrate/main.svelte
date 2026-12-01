<script>
	let n = 1;
	let count = $state(0);
	$effect(() => {
		count = 1;
	});
</script>

<noscript class="a" data-x={n}><p>no js</p></noscript>
<p>Count: {count}</p>
