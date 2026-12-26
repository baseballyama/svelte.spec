<script>
	import { getAbortSignal } from 'svelte';
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{api.last(api.signal(r, getAbortSignal()), 1)}{api.boom('sync')}
