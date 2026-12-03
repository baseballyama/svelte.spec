<script>
	let v = $state(5);
</script>

<ce-x-da-001 p={v}></ce-x-da-001>
<button onclick={async () => { await import('./Child.svelte'); }}>load</button>
<button onclick={() => (v = 7)}>update</button>
