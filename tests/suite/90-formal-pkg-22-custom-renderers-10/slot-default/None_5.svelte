<svelte:options runes={false} customRenderer="./embed.js" />
<script>
	export let m = 'd';
</script>
<slot>fallback <f>{m}</f></slot><slot name="side"></slot>
