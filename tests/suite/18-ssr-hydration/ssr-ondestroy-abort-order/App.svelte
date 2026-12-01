<script>
	import { getAbortSignal, onDestroy } from 'svelte';
	const signal = getAbortSignal();
	onDestroy(() => console.log('destroy aborted=' + signal.aborted));
</script>

<p>x</p>
