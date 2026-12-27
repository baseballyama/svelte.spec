<svelte:options runes={true} />

<script>
	let { children } = $props();
	let show = $state(false);
</script>

<p>{#if show}{@render children()}{/if}</p><button onclick={() => { show = true }}>x</button>
