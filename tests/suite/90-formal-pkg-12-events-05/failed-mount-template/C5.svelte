<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onping={h(22)} onpingcapture={h(23)} onwheel={h(24)} />
<svelte:document onping={h(25)} onpingcapture={h(26)} onwheel={h(27)} />
<svelte:body onping={h(28)} onpingcapture={h(29)} onwheel={h(30)} />
