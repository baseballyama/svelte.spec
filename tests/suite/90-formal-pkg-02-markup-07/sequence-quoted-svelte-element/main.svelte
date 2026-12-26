<script>
	import C from './C.svelte';
	let { s = 1 } = $props();
</script>

<svelte:element this={'p'} a="{s, s}"></svelte:element>
