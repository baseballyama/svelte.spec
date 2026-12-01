<script>
	import { create } from './state.svelte.js';

	const x = await Promise.resolve(1);
	const d = await create(Promise.resolve(7));
</script>

<p>{d.value} {x}</p>
