<script>
	import { api, api as io } from './api.js';

	let { x0, r, s } = $props();
	let x1 = await io.load(s, 0);
</script>

<svelte:boundary>gone{x1}{#snippet failed(x9)}F:{x9}{/snippet}</svelte:boundary>c{x0}
