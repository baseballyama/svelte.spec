<script>
	import { getAbortSignal } from 'svelte';

	const signal = getAbortSignal();
	globalThis.__async_ssr_abort_signal = signal;

	const value = await Promise.resolve('ready');
</script>

<p>{value} {signal.aborted}</p>
