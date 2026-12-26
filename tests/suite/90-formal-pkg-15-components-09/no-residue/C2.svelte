<svelte:options runes={true} />

<script>
	let { at } = $props();
	let x0 = $state(0);
</script>

<b id={at}></b>
{#if x0}
	<i id="{at}.0.0.0"></i>
{/if}
