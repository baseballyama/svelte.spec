<script>
	import './media.js';
	import { innerWidth } from 'svelte/reactivity/window';
</script>

<p>{innerWidth.current ?? 'unknown'}</p>
