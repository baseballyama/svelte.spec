<script>
	import Inner from './Inner.svelte';
	export let a;
	export let b;
</script>

<Inner {b}>
	<svelte:fragment let:innerCall slot="inner_slot">
		<slot outerCall={() => innerCall(a)} />
	</svelte:fragment>
</Inner>
