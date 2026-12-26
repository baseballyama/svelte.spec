<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{#if (await api.load(r, 0))}{api.say(r, 1)}{/if}
