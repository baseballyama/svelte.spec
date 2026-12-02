<script>
	const props = { onclick: 'alert(1)', ONMOUSEOVER: 'x', onFocus: 'y', title: 't' };
</script>

<svelte:element this="div" {...props}>a</svelte:element>
<svelte:element this="span" onclick={() => {}} onping={() => {}} title="u">b</svelte:element>
