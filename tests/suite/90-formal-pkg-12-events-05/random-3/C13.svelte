<script>
	import { fires, h, run, s } from './page.svelte.js';
</script>

<video data-k="27" onping={h(63, 'stop')}></video>
<svelte:document onwheelcapture={h(70)} />
<div data-k="28" onpointerenter={h(64)} onclickcapture={h(65)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
<svelte:window onclickcapture={h(67)} onpointerenter={h(68)} onpointerdown={h(69)} />
<svelte:body onping={h(71)} onclick={h(72)} onpointerenter={h(73)} />
<input data-k="29" type="checkbox" onchange={h(66)} bind:checked={s.v[3]} />
