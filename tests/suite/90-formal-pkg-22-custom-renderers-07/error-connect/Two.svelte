<script>
	import Three from './Three.svelte';
	let { b } = $props();
</script>
{#if b}<Three />{/if}
