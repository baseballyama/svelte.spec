<script>
	let data = $state({ num: 2 });
	function expire() {
		data.num -= 1;
		if (data.num <= 0) data = undefined;
	}
</script>

{#if data}<button onclick={expire}>click</button><p>expires in {data.num}</p>{/if}
