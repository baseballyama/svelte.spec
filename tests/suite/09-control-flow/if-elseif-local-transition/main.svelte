<script>
	import { fade } from 'svelte/transition';

	let x = $state(false);
</script>

<button onclick={() => (x = !x)}>toggle</button>
<output>{#if x}<i>x</i>{:else if true}<p transition:fade={{ duration: 100 }}>chain</p>{/if}</output>
<output>{#if x}<i>x</i>{:else}{#if true}<p transition:fade={{ duration: 100 }}>nested</p>{/if}{/if}</output>
