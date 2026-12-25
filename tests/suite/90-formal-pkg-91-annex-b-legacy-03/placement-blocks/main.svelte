<script>
	let x = 0;
	{
		$: x = 1;
	}
	if (x) $: x = 2;
	for (const i of [1]) {
		$: x = i;
	}
	other: $: x = 4;
</script>

<p>text</p>
