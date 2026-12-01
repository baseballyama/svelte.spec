<script>
	import { writable } from 'svelte/store';
	const store = writable(() => console.log('first'));
</script>

<button onclick={$store}>store</button>
<button onclick={() => store.set(() => console.log('second'))}>change</button>
