<script>
	import { logged } from './store.js';
	const s = logged('v', 's');
	let show = $state(false);
</script>

<button onclick={() => (show = true)}>show</button>
{#if show}<p>{$s}</p>{/if}
