<script>
	import Widget from './Widget.svelte';
	let { c } = $props();
</script>

<figure><img src="a" alt="a" />{#if c}<figcaption>{c}</figcaption>{/if}</figure>
<figure><Widget><figcaption>x</figcaption></Widget></figure>
<svelte:element this={c}><figcaption>x</figcaption></svelte:element>
