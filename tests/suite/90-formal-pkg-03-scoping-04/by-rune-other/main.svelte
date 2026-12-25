<script>
	let { props = 'p' } = $props();
	let state = $derived('a');
	let derived = $state.raw('b');
	let effect = $state('c');
	const all = $derived(state + derived + effect);
</script>

<p>{$effect.tracking() !== undefined}</p>
<p>{props} {all}</p>
