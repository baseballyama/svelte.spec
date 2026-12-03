<script>
	import Widget from './Widget.svelte';
	let { tag } = $props();
</script>

<figure><Widget><figcaption>x</figcaption></Widget></figure>
<svelte:element this={tag}><figcaption>x</figcaption></svelte:element>
<figure><div><figcaption>x</figcaption></div></figure>
