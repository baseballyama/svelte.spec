<script>
	import { setContext } from 'svelte';
	let show = $state(false);
	const result = $derived.by(() => {
		setContext('k', 1);
		return 'no error';
	});
</script>

<button onclick={() => (show = true)}>show</button>
<output>{#if show}{result}{/if}</output>
