<svelte:options customElement={{ tag: 'ce-t-boolean-inference-local', props: { flag: {}, big: {}, state: {} } }} />

<script module>
	const big = false;
</script>

<script>
	let { ...rest } = $props();
	let flag = true;
	let state = $state(false);
</script>

<p>{JSON.stringify([rest.flag, rest.big, rest.state, flag, big, state])}</p>
