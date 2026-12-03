<script>
	let show_extra = false;
	const attributes = { 'aria-label': 'choice' };
</script>

<button on:click={() => (show_extra = !show_extra)}>t</button>
<select {...attributes}>
	<option value="">Choose an option</option>
	<option value="first">First</option>
	{#if show_extra}
		<option value="extra">Extra</option>
	{/if}
</select>
<select {...{ value: undefined }}><option>a</option><option selected>b</option></select>
