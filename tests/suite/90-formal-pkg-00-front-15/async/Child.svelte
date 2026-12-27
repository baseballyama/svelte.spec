<script>
	import { ok } from './helpers.js';

	let { v } = $props();
</script>

<u>{v}{await ok('!')}</u>
