<script>
	import { h } from './page.svelte.js';
	import C6 from './C6.svelte';
	import C7 from './C7.svelte';
	import C8 from './C8.svelte';
</script>

<C6 />
<svelte:body onping={h(37)} onclick={h(38)} onpointerenter={h(39)} />
<C7 />
<C8 />
