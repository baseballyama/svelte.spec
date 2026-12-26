<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import Dom from './Dom.svelte';
	import Z from './Z.svelte';
	let { s, f } = $props();
	enter("component A");
</script>
<Z s={s} f={f} /><box><Dom s={s} f={f} /></box>
