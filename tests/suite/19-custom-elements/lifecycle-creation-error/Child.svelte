<svelte:options customElement="ce-t-creation-error" />

<script>
	import { getAbortSignal } from 'svelte';

	let { fail = 'no' } = $props();
	if (fail === 'yes') getAbortSignal();
</script>

<p>ok</p>
