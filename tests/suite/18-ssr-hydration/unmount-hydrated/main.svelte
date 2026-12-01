<script>
	import { onDestroy, unmount } from 'svelte';
	onDestroy(() => console.log('destroyed'));
	export const api = { unmount };
</script>

<p>hydrated</p>
<button>click</button>
