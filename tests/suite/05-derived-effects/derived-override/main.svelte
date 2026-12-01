<script>
	let likes = $state(1);
	let shown = $derived(likes);
</script>

<button onclick={() => (shown += 10)}>optimistic</button>
<button onclick={() => likes++}>server</button>
<output>{shown}</output>
