<script>
	let v = $state([1,2]);
</script>

<ce-x-da-005 p={v}></ce-x-da-005>
<button onclick={async () => { await import('./Child.svelte'); }}>load</button>
<button onclick={() => (v = 7)}>update</button>
