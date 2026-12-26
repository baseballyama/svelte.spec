<script>
	import { api, api as io } from './api.js';
	import P11_0 from './P11_0.svelte';

	let { x0, r, s } = $props();
	let x1 = await io.load(s, 0);
</script>

<P11_0 x0={(x1 + 1)} {r} s={r} />
