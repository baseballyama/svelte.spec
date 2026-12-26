<script>
	import { api, api as io } from './api.js';

	let { r, s } = $props();
</script>

<p>{api.say(r, 1)}</p>{(await api.load(r, 0))}{api.say(r, 2)}
