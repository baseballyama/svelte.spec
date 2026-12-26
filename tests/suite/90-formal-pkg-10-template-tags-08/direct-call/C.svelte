<script>
	import { attempt } from './lib.js';
	let { a, children } = $props();
</script>

<u><i>{attempt(() => a())}</i><i>{attempt(() => a(children))}</i></u>
