<script lang="ts">
	let { x } = $props();
</script>

{#snippet f<T U>(a: T)}{a}{/snippet}
{@render f(x)}
