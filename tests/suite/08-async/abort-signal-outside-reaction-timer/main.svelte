<script>
	import { getAbortSignal } from 'svelte';

	$effect(() => {
		setTimeout(() => getAbortSignal());
	});
</script>
