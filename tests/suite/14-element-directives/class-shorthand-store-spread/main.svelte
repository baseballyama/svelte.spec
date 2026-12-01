<script>
	import { writable } from 'svelte/store';
	const active = writable(true);
</script>

<button onclick={() => active.update((v) => !v)}>toggle</button>
<div class:$active {...{ id: 'x' }}></div>
