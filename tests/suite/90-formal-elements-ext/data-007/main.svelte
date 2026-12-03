<script>
	let v = $state("x");
</script>

<ce-x-da-007 p={v}></ce-x-da-007>
<button onclick={async () => { await import('./Child.svelte'); }}>load</button>
<button onclick={() => (v = [6])}>update</button>
