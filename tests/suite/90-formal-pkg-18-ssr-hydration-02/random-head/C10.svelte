<svelte:options runes css="injected" />

<script>
	import C11 from './C11.svelte';

	let { a: v0 = 'fa', b: v1 } = $props();
	let v2 = $state(v0);
</script>

{#if false}<i data-x={v2}>{'b'}</i><u>{v0}</u>{:else if false}<u>{'a'}</u><b style:color={'red'}>{v0}</b><u>{v1}</u>{/if}{@html '<s>h<\/s>'}<C11 a={v0} b={v2} />

<style>
	:global(p) {
		--c1: 1;
	}
</style>
