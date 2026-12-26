<script>
	import { h, s } from './page.svelte.js';
</script>

<input data-k="8" type="checkbox" onchange={h(12)} bind:checked={s.v[3]} />
<svelte:body onpingcapture={h(14)} />
<video data-k="9" onpingcapture={h(13)}></video>
<audio data-k="10"></audio>
