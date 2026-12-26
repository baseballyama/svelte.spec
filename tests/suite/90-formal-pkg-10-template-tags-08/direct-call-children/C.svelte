<script>
	import { attempt } from './lib.js';
	let { children } = $props();
</script>

<p><i>{attempt(() => children())}</i><i>{attempt(() => children(0))}</i></p>
