<script>
	import Counter from './Counter.svelte';
	import { shared } from './store.svelte.js';
	shared.count = 0;
</script>

<Counter />
<Counter />
