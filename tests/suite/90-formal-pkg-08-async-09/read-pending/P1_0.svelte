<script>
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	let x1 = await io.load(s, 1);
</script>

{x1}
