<script>
	import { api, api as io } from './api.js';
	import P5_0 from './P5_0.svelte';

	let { r, s } = $props();
</script>

<P5_0 x0={(await api.load(r, 0))} {r} s={r} />
