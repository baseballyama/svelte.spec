<script>
	import { h } from './page.svelte.js';
	import C11 from './C11.svelte';
	import C15 from './C15.svelte';
</script>

<C11 />
<svelte:document onpointerenter={h(89)} onwheel={h(90)} />
<svelte:body onpointerenter={h(91)} onping={h(92)} />
<C15 />
