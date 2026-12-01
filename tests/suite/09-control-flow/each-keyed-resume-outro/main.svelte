<script>
	import { fade } from 'svelte/transition';

	let show = $state(true);
	const items = $derived(show ? ['a', 'b'] : ['a']);
</script>

<button onclick={() => (show = !show)}>toggle</button>
<output>{#each items as item (item)}<p out:fade={{ duration: 100 }}>{item}</p>{/each}</output>
