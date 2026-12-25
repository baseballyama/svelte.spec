<script>
	import { say, custom, logged, objects } from './stores.js';
	let shown = $state(false);
	const s = custom(0, { init: 1 });
</script>

<button onclick={() => { s.set(2) }}></button>
<button onclick={() => { shown = true }}></button>
<button onclick={() => { shown = false }}></button>
<button onclick={() => { s.set(3) }}></button>
<button onclick={() => { shown = true }}></button>
<button onclick={() => { s.set(4) }}></button>

{#if shown}{say(() => $s)}{/if}
