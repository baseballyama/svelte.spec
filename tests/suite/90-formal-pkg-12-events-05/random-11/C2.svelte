<script>
	import { h } from './page.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

<svelte:body onwheel={h(13)} onping={h(14)} />
<svelte:document onwheel={h(11)} onwheelcapture={h(12)} />
<svelte:window onpointerdown={h(10)} />
<div data-k="3" onpointerentercapture={h(8)} onpointerenter={h(9)}>
	<C3 />
</div>
<C4 />
