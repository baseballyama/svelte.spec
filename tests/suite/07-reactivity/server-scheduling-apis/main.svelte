<script>
	import { flushSync, tick, settled, untrack, getAbortSignal } from 'svelte';
	const flushed = flushSync();
	const untracked = untrack(() => 42);
	const t = tick();
	const s = settled();
	const signal = getAbortSignal();
	t.then((v) => console.log('tick ' + v));
	s.then((v) => console.log('settled ' + v));
	setTimeout(() => {
		const outside = getAbortSignal();
		console.log('outside ' + (outside instanceof AbortSignal) + ' ' + outside.aborted + ' ' + (outside !== signal));
	});
</script>

<p>{String(flushed)} {untracked} {t instanceof Promise} {s instanceof Promise} {signal instanceof AbortSignal} {signal.aborted}</p>
