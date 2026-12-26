<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<svelte:document onping={h(17)} />
<svelte:window onping={h(16)} />
<div data-k="8" onpointerenter={h(14)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<div data-k="9" onping={h(15)}></div>
