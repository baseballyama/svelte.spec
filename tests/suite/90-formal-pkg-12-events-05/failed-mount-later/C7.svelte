<script>
	import { h, s } from './page.svelte.js';
	import C8 from './C8.svelte';
	import C9 from './C9.svelte';
</script>

<C8 />
<div data-k="1">
	{#if s.v[0]}
	{:else}
		<C9 />
	{/if}
</div>
<svelte:window onping={h(49)} onpingcapture={h(50)} onwheel={h(51)} />
<svelte:document onping={h(52)} onpingcapture={h(53)} onwheel={h(54)} />
<svelte:body onping={h(55)} onpingcapture={h(56)} onwheel={h(57)} />
