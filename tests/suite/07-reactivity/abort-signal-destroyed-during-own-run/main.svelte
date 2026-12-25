<script>
	import { flushSync, getAbortSignal } from 'svelte';

	let step = $state(0);
	let created = 0;

	$effect.pre(() => {
		console.log(`parent ${step}`);
		$effect(() => {
			if (created++ > 0) return;
			const signal = getAbortSignal();
			signal.addEventListener('abort', () => console.log('aborted'));
			step = 1;
			flushSync();
			console.log(`${signal.aborted} ${getAbortSignal() === signal}`);
		});
	});
</script>
