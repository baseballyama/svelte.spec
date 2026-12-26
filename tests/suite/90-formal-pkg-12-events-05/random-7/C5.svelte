<script>
	import { h } from './page.svelte.js';
</script>

<svelte:body onwheel={h(48)} onclickcapture={h(49)} />
<div data-k="17" onclick={h(44)} onwheel={h(45)}></div>
<svelte:document onwheel={h(47)} />
<svelte:window onping={h(46)} />
