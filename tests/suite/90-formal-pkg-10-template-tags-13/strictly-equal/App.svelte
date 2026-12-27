<script>
	import { v } from './values.svelte.js';
</script>

<p>{@html (v.n, v.a)}</p>-{@html (v.n, v.a)}-<p>{@html (v.n, v.b)}</p>{@html (v.n, v.b)}
