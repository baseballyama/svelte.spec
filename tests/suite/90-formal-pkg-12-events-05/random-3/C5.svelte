<script>
	import { h } from './page.svelte.js';
	import C6 from './C6.svelte';
</script>

<svelte:document onclick={h(27, 'stop')} onwheelcapture={h(28)} onpointerdown={h(29, 'stop')} />
<C6 />
