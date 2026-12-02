<script>
	import { getAbortSignal } from 'svelte';

	let count = $state(0);

	async function check(c) {
		if (c) {
			await 0;
			getAbortSignal();
		}
		return c;
	}
</script>

<button onclick={() => count++}>increment</button>
<p>{await check(count)}</p>
