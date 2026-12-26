<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<p a="{s}"></p>
<svelte:element this={'x-a'} a="{s}"></svelte:element>
<svelte:component this="{C}" />
