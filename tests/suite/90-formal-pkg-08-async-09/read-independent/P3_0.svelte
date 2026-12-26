<script>
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	let x1 = (x0 + 1);
	await io.load(s, 3);
</script>

<b title={x1}>{x0}</b>
