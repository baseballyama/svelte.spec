<script>
	import './media.js';
	import { MediaQuery } from 'svelte/reactivity';

	const wide = new MediaQuery('min-width: 14px', true);
</script>

<p>{wide.current ? 'wide' : 'narrow'}</p>
<button onclick={() => window.__specMedia.set('(min-width: 14px)', !wide.current)}>toggle</button>
