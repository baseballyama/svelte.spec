<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<p>a</p><svelte:boundary><p>{(await api.load(r, 0))}</p>{#snippet pending()}P1{/snippet}</svelte:boundary>b
