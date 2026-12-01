<script>
	import { create } from './state.svelte.js';

	const d = create(Promise.resolve(7));
</script>

<p>{(await d).value}</p>
