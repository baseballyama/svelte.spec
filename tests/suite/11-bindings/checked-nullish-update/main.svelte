<script>
	let c = $state(true);
</script>

<input type="checkbox" bind:checked={c} />
<button onclick={() => (c = null)}>null</button>
<button onclick={() => (c = 'yes')}>yes</button>
<output>{String(c)}</output>
