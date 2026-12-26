<script>
	import { api } from './api.svelte.js';

	export const x0 = 3;
	export const x1 = await api.load(0);
</script>

<p id="t0-0">{x1}</p>
