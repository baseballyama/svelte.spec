<script>
	let v = $state(true);
</script>

<ce-x-da-003 p={v}></ce-x-da-003>
<button onclick={async () => { await import('./Child.svelte'); }}>load</button>
<button onclick={() => (v = false)}>update</button>
