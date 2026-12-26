<script>
	import { h } from './page.svelte.js';
	import C2 from './C2.svelte';
</script>

<C2 />
<svelte:document onpointerenter={h(60)} onpointerdown={h(61)} />
<svelte:window onping={h(58)} onpointerentercapture={h(59)} />
