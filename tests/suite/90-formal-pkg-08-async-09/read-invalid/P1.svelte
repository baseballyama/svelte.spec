<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<p title={(await api.load(r, 0))}>{api.say(r, 1)}</p>
