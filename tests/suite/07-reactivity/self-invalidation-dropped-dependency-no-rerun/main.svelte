<script>
	let first = $state(true);
	let source = $state(0);
	let other = $state(0);

	$effect(() => {
		if (first) {
			console.log('first', source);
		} else {
			console.log('second', other);
			source = 1;
		}
	});
</script>

<button onclick={() => (first = false)}>second</button>
<button onclick={() => other++}>other</button>
