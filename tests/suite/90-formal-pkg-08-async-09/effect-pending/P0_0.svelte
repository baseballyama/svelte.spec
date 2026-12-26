<script>
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	let x1 = ($effect.pending() + 0);
	let x2 = await io.load(s, 0);
	let x3 = ($effect.pending() + x2);
</script>

{x0} {x1} {x3} {$effect.pending()}
