<script>
	import { getAbortSignal as getAbortSignalInScript } from 'svelte';
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	io.last(io.signal(s, getAbortSignalInScript()), 0);
</script>

{(await api.load(r, 0))}{(await api.load(r, 1))}
