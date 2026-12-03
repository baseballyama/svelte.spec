<script>
	let v = $state([3]);
</script>

<ce-x-da-006 p={v}></ce-x-da-006>
<button onclick={async () => { await import('./Child.svelte'); }}>load</button>
<button onclick={() => (v = [4,5])}>update</button>
