<script>
	import { h } from './page.svelte.js';
</script>

<svelte:window onping={h(2, [[1,false]])} />
