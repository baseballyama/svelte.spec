<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<div data-k="21" onpointerenter={h(56)} onpingcapture={h(57)}></div>
<div data-k="22" onwheel={h(58)} onclick={h(59)} use:run={fires('ping', true)} {@attach fires('ping', false)}></div>
<svelte:window onclick={h(63)} />
<div data-k="23" onwheelcapture={h(60)} onclick={h(61)} onpointerenter={h(62)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
