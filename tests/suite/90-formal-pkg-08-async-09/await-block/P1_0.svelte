<script>
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	let x1 = await io.load(s, 1);
</script>

{#await (await x1)}P3{:then x2}{/await}
