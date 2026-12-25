<script lang="ts">
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#snippet s(x)}x{/snippet}
{@render (s.call as any)()}
