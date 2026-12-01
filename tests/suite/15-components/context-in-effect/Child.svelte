<script>
	import { getContext } from 'svelte';
	let n = $state(0);
	const derived = $derived(`${getContext('k')} ${n}`);
	$effect(() => console.log('effect', getContext('k'), n));
</script>

<button onclick={() => n++}>{derived}</button>
