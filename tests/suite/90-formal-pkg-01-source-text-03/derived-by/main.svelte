<script>
	export const { a, b: [c] } = $derived.by(() => ({ a: 1, b: [2] }));
</script>

<p>text</p>
