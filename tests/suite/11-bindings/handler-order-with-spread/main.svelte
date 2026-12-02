<script>
	let simple = $state(false);
	let simpleCopy = $state(false);
	let spread = $state(false);
	let spreadCopy = $state(false);
	let rest = $state(() => ({}));
</script>

<input type="checkbox" onchange={() => (simpleCopy = simple)} bind:checked={simple} />
<input type="checkbox" onchange={() => (spreadCopy = spread)} {...rest()} bind:checked={spread} />
<output>{simple} {simpleCopy} {spread} {spreadCopy}</output>
