<script>
	import { getContext, setContext } from 'svelte';
	const { api } = $props();
	setContext('owner', 0);
	const note = (id) => api.made.push([0, id, getContext('owner')]);
	const wait = () => new Promise((resolve) => api.calls.push([0, resolve]));

	note(0);
	const d0 = $derived(show_(0));
	await wait();
	note(1);
	$effect(() => () => api.gone.push([0, 1]));
	note(2);
	$effect.pre(() => () => api.gone.push([0, 2]));
	await wait();
	note(3);
	const d3 = $derived(show_(3));
	note(4);
	$effect(() => () => api.gone.push([0, 4]));

	function show_(id) {
		return id;
	}
</script>

<p>{d0} {d3}</p>
