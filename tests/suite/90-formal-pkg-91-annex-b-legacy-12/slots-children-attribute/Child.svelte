<svelte:options runes={false} />

<script>
	export let children = undefined;
</script>

<p>{$$slots.default}|{$$slots.children}|{$$slots.x}|<slot>fallback</slot></p>
