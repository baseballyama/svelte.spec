<svelte:options customElement={{ tag: 'ce-t-lifecycle-dev', props: { flag: { type: 'Boolean', reflect: true } } }} />

<script>
	let { name = 'world', flag = false } = $props();

	$effect(() => {
		console.log('effect ' + name);
		return () => console.log('teardown ' + name);
	});
</script>

<p>{name} {flag}</p>
<slot />
