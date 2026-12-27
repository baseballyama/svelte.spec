<script>
	import { h } from './page.svelte.js';
</script>

<svelte:document onping={h(8)} onpingcapture={h(9)} onwheel={h(10)} />
