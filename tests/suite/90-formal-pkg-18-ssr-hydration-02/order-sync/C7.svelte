<svelte:options runes />

<script>
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';

	let { a: v0 } = $props();
</script>

<svelte:head><meta name={v0} /><title>{v0}</title></svelte:head><C8 a={'1.1'} /><b><C9 a={'1.2'} /></b>
