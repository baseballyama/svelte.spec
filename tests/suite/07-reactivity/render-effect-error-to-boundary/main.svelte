<script>
	let count = $state(0);
	const obj = {
		get value() {
			if (count === 1) throw new Error('render failed');
			return count;
		}
	};
</script>

<svelte:boundary onerror={(e) => console.log('onerror ' + e.message)}>
	<p>{obj.value}</p>
	{#snippet failed()}<p>failed</p>{/snippet}
</svelte:boundary>
<button onclick={() => count++}>inc</button>
