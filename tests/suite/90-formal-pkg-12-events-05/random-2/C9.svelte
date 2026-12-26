<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<svelte:window onwheel={h(81)} />
<div data-k="37" onping={h(80)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
