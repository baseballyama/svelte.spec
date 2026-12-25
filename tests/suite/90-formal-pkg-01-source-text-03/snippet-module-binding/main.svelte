<script module>
	import I from './I.svelte';
	const m = 1;
	export { a };
</script>

{#snippet a(p = m)}{m}<I />{/snippet}
