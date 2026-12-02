<script>
	$: ({ a } = { a: b });
	$: [b] = [a];
</script>

{a}{b}
