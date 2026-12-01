<svelte:options customElement={{ tag: 'ce-t-legacy-props', props: { flag: {} } }} />

<script>
	export let flag = false;
	export let name = 'n';
	$: doubled = name + name;
</script>

<p>{flag} {name} {doubled}</p>
