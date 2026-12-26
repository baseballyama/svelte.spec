<script>
	let u = $state(5);
</script>

{#snippet f(a = [b].length, b = 1)}<i>{a}{b}</i>{/snippet}{@render f(u)}<button onclick={() => { u = undefined }}>x</button>
