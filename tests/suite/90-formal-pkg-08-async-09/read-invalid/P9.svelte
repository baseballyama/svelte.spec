<script>
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	await io.load(s, 0);
	let x1 = 5;
</script>

<p title={x1}></p>
