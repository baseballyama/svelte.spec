<script>
	import { none } from './lib.js';
</script>

{#snippet f({ a } = none.x)}<i>{a}</i>{/snippet}{@render f({ a: 1 })}
