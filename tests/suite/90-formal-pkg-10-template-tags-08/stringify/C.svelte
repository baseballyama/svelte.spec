<script>
	import { attempt } from './lib.js';
	let { a, children } = $props();
</script>

<u><i>{attempt(() => String(a))}</i><i>{attempt(() => String(children))}</i></u>
