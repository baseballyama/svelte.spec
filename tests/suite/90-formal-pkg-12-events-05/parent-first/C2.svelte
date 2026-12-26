<script>
	import { h } from './page.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

<C3 />
<div data-k="1">
	<C4 />
</div>
<svelte:window onping={h(19)} onpingcapture={h(20)} onwheel={h(21)} />
<svelte:document onping={h(22)} onpingcapture={h(23)} onwheel={h(24)} />
<svelte:body onping={h(25)} onpingcapture={h(26)} onwheel={h(27)} />
