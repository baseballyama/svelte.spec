<script>
	import { getAbortSignal } from 'svelte';
	let { found } = $props();
	const first = getAbortSignal();
	const second = (await Promise.resolve(1), getAbortSignal());
	found.push(first, second);
</script>

<p>{second.aborted}</p>
