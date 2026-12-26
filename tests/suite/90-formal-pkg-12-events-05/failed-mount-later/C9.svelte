<script>
	import { h } from './page.svelte.js';
	import C10 from './C10.svelte';
</script>

<svelte:window onping={h(40)} onpingcapture={h(41)} onwheel={h(42)} />
<svelte:document onping={h(43)} onpingcapture={h(44)} onwheel={h(45)} />
<svelte:body onping={h(46)} onpingcapture={h(47)} onwheel={h(48)} />
<C10 />
