<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

{api.boom('early')}{(await api.load(r, 0))}
