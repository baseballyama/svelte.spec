<script>
	import { createEventDispatcher } from 'svelte';
	const dispatch = createEventDispatcher();
</script>

<button class="fwd" on:click>forwarded</button>
<button class="disp" on:click={() => dispatch('custom', 42)}>dispatch</button>
