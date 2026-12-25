<script>
	import C from './C.svelte';
	let o = { s: 1 }, call = 's', y = 1, z = 2;
</script>

{#snippet q()}<box>{@html o}</box>{/snippet}
