<script>
	import { getContext, setContext } from 'svelte';
	const { api } = $props();
	setContext('owner', 0);
	const note = (id) => api.made.push([0, id, getContext('owner')]);
	const wait = () => new Promise((resolve) => api.calls.push([0, resolve]));

	await wait();
	note(0);
	$effect(() => () => api.gone.push([0, 0]));
	await wait();
	note(1);
	$effect.pre(() => () => api.gone.push([0, 1]));
	note(2);
	$effect(() => () => api.gone.push([0, 2]));
</script>

<p></p>
