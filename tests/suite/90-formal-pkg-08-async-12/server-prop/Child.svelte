<script>
	import { q } from './calls.js';

	let { p0, p1, p2 } = $props();
</script>

<b>{p0 + p1}</b><b>{await q(2, p0)}</b><b>{p2}</b>
