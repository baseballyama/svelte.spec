<script>
	import { getContext, setContext } from 'svelte';
	const { api } = $props();
	setContext('owner', 1);
	const note = (id) => api.made.push([1, id, getContext('owner')]);
	const wait = () => new Promise((resolve) => api.calls.push([1, resolve]));

	await wait();
	note(0);
	$effect.pre(() => () => api.gone.push([1, 0]));
	note(1);
	$effect(() => () => api.gone.push([1, 1]));
	await wait();
	note(2);
	const d2 = $derived(show_(2));
	note(3);
	$effect(() => () => api.gone.push([1, 3]));

	function show_(id) {
		return id;
	}
</script>

<p>{d2}</p>
