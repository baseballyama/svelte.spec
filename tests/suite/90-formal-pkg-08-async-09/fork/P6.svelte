<script>
	import { hydrate } from 'svelte';
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{hydrate(null, {})}
