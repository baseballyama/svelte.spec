<script>
	let f = $state();
</script>

{#snippet a()}<i>a</i>{/snippet}{#if f !== undefined}{@render f()}{/if}<button onclick={() => { f = a }}>x</button><button onclick={() => { f = null }}>x</button>
