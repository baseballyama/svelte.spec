<script>
	import { getAbortSignal } from 'svelte';
	const { api } = $props();
	const { q, run } = api;
	const onAbort = (fn) => getAbortSignal().addEventListener('abort', fn);

	$effect.pre(() => void run(0, () => api.s0, onAbort));
	$effect(() => void run(1, () => api.s1, onAbort));
	$effect(() => void run(2, () => api.s0, onAbort));
</script>

<p>gone</p>
