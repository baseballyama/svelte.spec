<script>
	import { fires, h, run } from './page.svelte.js';
	import C8 from './C8.svelte';
	import C10 from './C10.svelte';
</script>

<C8 />
<div data-k="40" onping={h(96)}>
	<div data-k="41" onwheelcapture={h(85)} onwheel={h(86)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
	<C10 />
</div>
<svelte:body onclick={h(98, 'stop')} onping={h(99)} />
<svelte:document onpointerentercapture={h(97, 'stop')} />
