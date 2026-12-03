<script>
	let v = $state(5);
</script>

<ce-x-da-000 p={v}></ce-x-da-000>
<button onclick={async () => { await import('./Child.svelte'); }}>load</button>
<button onclick={() => (v = 7)}>update</button>
