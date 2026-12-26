<script>
	import { api } from './api.svelte.js';

	const x0 = $derived(await api.load(0));
</script>

