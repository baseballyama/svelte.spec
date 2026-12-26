<script>
	import { J } from './lib.js';
</script>

{#snippet f([...r])}<i>{J(r)}</i>{/snippet}{@render f(undefined)}
