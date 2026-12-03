<script>
	let v = $state(5);
</script>

<ce-x-da-002 p={v}></ce-x-da-002>
<button onclick={async () => { await import('./Child.svelte'); }}>load</button>
<button onclick={() => (v = "q")}>update</button>
