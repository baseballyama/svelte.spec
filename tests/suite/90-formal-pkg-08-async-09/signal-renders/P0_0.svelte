<script>
	import { getAbortSignal, getAbortSignal as getAbortSignalInScript } from 'svelte';
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	io.last(io.signal(s, getAbortSignalInScript()), 0);
</script>

{(x0 + api.last(api.signal(r, getAbortSignal()), 6))}
