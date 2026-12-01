<script>
	let count = $state(1);
	let left = $derived(count * 2);
	let right = $derived(count * 3);
	let sum = $derived.by(() => {
		console.log('sum');
		return left + right;
	});
	$effect(() => {
		console.log(count + ' ' + left + ' ' + right + ' ' + sum);
	});
</script>

<button onclick={() => count++}>inc</button>
<p>{left + right === sum}</p>
