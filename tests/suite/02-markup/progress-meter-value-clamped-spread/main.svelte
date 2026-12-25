<script>
	let max = $state(12);
	let value = $state(12);

	$effect(() => {
		if (value > max) value = max;
	});
</script>

<button onclick={() => (max = 11)}>11</button>
<button onclick={() => (max = 14)}>14</button>

<progress {...{ value, max }}></progress>
<meter {...{ value, max }}></meter>
