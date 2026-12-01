<script>
	import { getAbortSignal } from 'svelte';
</script>

<button onclick={() => getAbortSignal()}>call</button>
