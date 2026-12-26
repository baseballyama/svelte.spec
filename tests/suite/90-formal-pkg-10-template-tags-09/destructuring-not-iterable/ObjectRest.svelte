<script>
	import { J } from './lib.js';
</script>

{#snippet f([...a])}<i>{J(a)}</i>{/snippet}{@render f({})}
