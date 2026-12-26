<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<div data-k="39" onwheel={h(77)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<div data-k="40" onwheel={h(78)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
<svelte:document onpointerdown={h(81)} />
<div data-k="41" onpointerdown={h(79)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<svelte:window onpingcapture={h(80)} />
