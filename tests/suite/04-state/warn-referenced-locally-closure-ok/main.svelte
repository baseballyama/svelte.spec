<script>
	let count = $state(0);
	count = 1;
	const get = () => count;
	const doubled = $derived(count * 2);
	$effect(() => {
		console.log(count);
	});
</script>
<button onclick={() => console.log(count)}>{count} {doubled} {get()}</button>
