<script module>
	export const { a, b: [c = 1, ...r] } = $derived({ a: 1, b: [2] });
</script>
