<script>
	import { oops } from './hydrate.js';
	import { state } from './state.svelte.js';
</script>
<i>{oops(state.b)}</i>
