<p>{(await Promise.resolve(true)) && getAbortSignal()}</p>

<script>
	import { getAbortSignal } from 'svelte';
</script>
