<script>
	import { none } from './lib.js';
</script>

{#snippet f({ a } = none)}<i>{a}</i>{/snippet}{@render f()}
