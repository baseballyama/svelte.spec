<script>
	let x = 0;
	{
		// svelte-ignore reactive_declaration_invalid_placement
		$: x = 1;
		$: x = 2;
	}
</script>

<p>text</p>
