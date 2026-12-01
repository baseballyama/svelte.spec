<script>
	import { getAbortSignal } from 'svelte';
	let count = $state(0);
	let show = $state(true);
	let d = $derived.by(() => {
		const c = count;
		$effect(() => {
			const s = getAbortSignal();
			s.addEventListener('abort', () => console.log('aborted ' + c));
			console.log('effect ' + c);
			return () => console.log('teardown ' + c + ' aborted=' + s.aborted);
		});
		return c;
	});
</script>

<button onclick={() => count++}>inc</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}<p>{d}</p>{/if}
