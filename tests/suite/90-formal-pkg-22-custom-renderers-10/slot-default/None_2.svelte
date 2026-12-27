<svelte:options runes={false} />
<script>
	export let m = 'd';
</script>
<slot>fallback <f>{m}</f></slot><slot name="side"></slot>
