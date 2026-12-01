<script module>
	export const x = typeof foo;
</script>

{#snippet foo()}x{/snippet}
<p>{x}</p>
