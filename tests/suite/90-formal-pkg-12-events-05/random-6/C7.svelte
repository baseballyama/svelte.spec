<script>
	import { h, s } from './page.svelte.js';
</script>

<video data-k="13"></video>
<audio data-k="14" onwheelcapture={h(25)}></audio>
<input data-k="15" type="checkbox" onchange={h(26)} bind:checked={s.v[2]} />
<svelte:document onpointerdowncapture={h(27)} onclick={h(28)} onpointerentercapture={h(29)} />
