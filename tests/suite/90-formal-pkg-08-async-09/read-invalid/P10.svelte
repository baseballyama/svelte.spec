<script>
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	let x1 = 5;
	await io.load(s, 0);
	x1 = 6;
</script>

{x0}{#if x1}a{/if}
