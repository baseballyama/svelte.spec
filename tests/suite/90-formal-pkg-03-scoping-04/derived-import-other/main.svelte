<script>
	import { derived } from './svelte/store.js';
</script>

<p>{$derived('x')}</p>
