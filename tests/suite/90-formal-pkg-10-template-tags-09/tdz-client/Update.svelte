<script>
	let u = $state(5);
</script>

{#snippet f(a = b, b = 1)}<i>{#if a || true}{b}{/if}</i>{/snippet}{@render f(u)}<button onclick={() => { u = undefined }}>x</button>
