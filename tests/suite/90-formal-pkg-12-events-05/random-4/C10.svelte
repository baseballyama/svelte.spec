<script>
	import { fires, h, run } from './page.svelte.js';
</script>

<div data-k="34" onwheel={h(71)} use:run={fires('click', true)} {@attach fires('ping', false)}></div>
<svelte:window onpointerdown={h(72, 'stop')} />
<svelte:document onpointerdown={h(73)} />
