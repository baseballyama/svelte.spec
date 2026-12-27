<svelte:options runes={false} customRenderer="./host.js" />
<script>
	export let m = 'd';
</script>
<slot>fallback <f>{m}</f></slot><slot name="side"></slot>
