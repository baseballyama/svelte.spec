<script>
	import { fade } from 'svelte/transition';

	let visible = $state(true);
</script>

<button onclick={() => (visible = !visible)}>toggle</button>
<output>{#if visible}<p transition:fade={{ duration: 100 }}>a</p>{/if}</output>
