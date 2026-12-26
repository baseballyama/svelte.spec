<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{#await (await api.load(r, 0))}{:then x1}{/await}
