<script>
	let v = $state("x");
</script>

<ce-x-da-004 p={v}></ce-x-da-004>
<button onclick={async () => { await import('./Child.svelte'); }}>load</button>
<button onclick={() => (v = false)}>update</button>
