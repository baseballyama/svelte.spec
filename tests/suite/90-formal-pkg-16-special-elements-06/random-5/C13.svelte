<script>
	import C14 from './C14.svelte';
	let { s } = $props();
</script>

{#key s.v4}
	<meta name="n73" />
	<meta name="n74" />
{/key}
<C14 {s} />
