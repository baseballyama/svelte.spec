<script>
	import { h, s } from './page.svelte.js';
</script>

<div data-k="30" onwheelcapture={h(64)} onclick={h(65)} onpointerentercapture={h(66, 'stop')}></div>
<input data-k="31" type="checkbox" onchange={h(67)} bind:checked={s.v[3]} />
