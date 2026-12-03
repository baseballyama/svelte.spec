<script>
	let show = $state(false);
	let count = $state(0);
	const d = $derived.by(() => {
		console.log('evaluate ' + count);
		return count * 2;
	});
</script>

<button onclick={() => count++}>inc</button>
<button onclick={() => (show = true)}>show</button>
{#if show}<p>{d}</p>{/if}
