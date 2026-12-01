<script>
	import { writable } from 'svelte/store';
	const active = writable(true);
</script>

<button onclick={() => active.update((v) => !v)}>toggle</button>
<p class:$active></p>
