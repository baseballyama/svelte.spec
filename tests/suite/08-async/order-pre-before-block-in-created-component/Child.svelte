<script>
	let { count } = $props();

	const show = (n) => {
		console.log('block ' + n);
		return true;
	};

	$effect.pre(() => {
		console.log('pre ' + count);
	});
</script>

{#if show(count)}<p>{count}</p>{/if}
