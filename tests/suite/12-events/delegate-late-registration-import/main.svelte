<script>
	let C = $state(null);
	let loaded = $state(false);
</script>

<button onclick={async () => { C = (await import('./Lazy.svelte')).default; loaded = true; }}>load</button>
{#if C}<C />{/if}
<output>{loaded}</output>
