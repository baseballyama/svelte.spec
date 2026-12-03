<script>
	import { onDestroy } from 'svelte';
	import { create } from './theme.svelte.js';

	const { store, themeState } = create();
	onDestroy(() => themeState.stop());

	let i = 0;
	const increment = () => {
		store.update(() => ({ theme: ++i % 2 == 0 ? 'dark' : 'light' }));
	};
</script>

<button onclick={increment}>+</button>
<p>{themeState.value.theme}</p>
