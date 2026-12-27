<svelte:options runes={false} />

<script>
	export let children = undefined;
	let show = false;
</script>

<p>{#if show}{@render children()}{/if}</p><button onclick={() => { show = true }}>x</button>
