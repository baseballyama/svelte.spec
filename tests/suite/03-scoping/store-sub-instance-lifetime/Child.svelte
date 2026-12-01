<script>
	import { s } from './store.js';
	let show = $state(true);
</script>

<button onclick={() => (show = !show)}>toggle</button>
{#if show}<p>{$s}</p>{/if}
