<svelte:options runes={false} customRenderer="./a.js" />
<script>
	export let m = 'd';
</script>
<slot>fallback <f>{m}</f></slot><slot name="side"></slot>
