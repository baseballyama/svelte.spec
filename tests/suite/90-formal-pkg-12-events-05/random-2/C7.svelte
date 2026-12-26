<script>
	import { h } from './page.svelte.js';
	import C8 from './C8.svelte';
	import C10 from './C10.svelte';
</script>

<svelte:window onpointerentercapture={h(85)} onpointerdowncapture={h(86)} />
<svelte:document onwheel={h(87)} onpointerdown={h(88)} onpointerentercapture={h(89)} />
<C8 />
<C10 />
