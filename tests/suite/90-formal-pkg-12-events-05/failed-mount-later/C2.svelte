<script>
	import { h, s } from './page.svelte.js';
	import C3 from './C3.svelte';
	import C4 from './C4.svelte';
</script>

<C3 />
<div data-k="1">
	{#if s.v[0]}
	{:else}
		<C4 />
	{/if}
</div>
<svelte:window onping={h(22)} onpingcapture={h(23)} onwheel={h(24)} />
<svelte:document onping={h(25)} onpingcapture={h(26)} onwheel={h(27)} />
<svelte:body onping={h(28)} onpingcapture={h(29)} onwheel={h(30)} />
