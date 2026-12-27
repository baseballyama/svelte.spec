<script>
	import Query from './Query.svelte';
	let shown = $state(false);
	let query = $state();
	export const show = (v) => (shown = v);
	export const assign = (v) => query.assign(v);
	export const resolve = (v) => query.resolve(v);
</script>

{#if shown}
	<Query bind:this={query} />
{/if}
