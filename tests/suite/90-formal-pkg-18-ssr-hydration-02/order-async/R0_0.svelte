<svelte:options runes css="injected" />

<script>
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

<svelte:head><meta name={'root 1'} /><title>{'root'}</title></svelte:head><C1 /><C2 /><C3 /><C4 />

<style>
	:global(p) {
		--c1: 1;
	}
</style>
