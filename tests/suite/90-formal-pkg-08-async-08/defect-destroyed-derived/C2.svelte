<script>
	import { api } from './api.svelte.js';

	const x0 = await api.load(1);
</script>

<p id="t2-0">{x0}</p>
