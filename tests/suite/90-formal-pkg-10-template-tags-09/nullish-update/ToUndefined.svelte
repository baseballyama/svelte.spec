<script>
	let o = $state([1]);
</script>

{#snippet f([a])}<i>{a}</i>{/snippet}{@render f(o)}<button onclick={() => { o = undefined }}>x</button>
