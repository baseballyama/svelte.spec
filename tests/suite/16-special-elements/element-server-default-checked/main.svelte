<script>
	let tag = 'input';
	let checkbox = { defaultChecked: true };
	let text = { defaultValue: 'v' };
</script>

<svelte:element this={tag} type="checkbox" defaultChecked={true} />
<svelte:element this={tag} type="checkbox" {...checkbox} />
<svelte:element this={tag} defaultValue="v" />
<svelte:element this={tag} {...text} />
