<script module>
	const prefix = '=';
	export { add, add as plus };
</script>

{#snippet add(a, b)}<p>{a} + {b} {prefix} {a + b}</p>{/snippet}
