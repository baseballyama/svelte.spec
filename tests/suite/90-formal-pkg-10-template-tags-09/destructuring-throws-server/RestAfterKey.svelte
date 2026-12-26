<script>
	import { J, none } from './lib.js';
</script>

{#snippet f({ [none.x]: a, ...r })}<i>{a}{J(r)}</i>{/snippet}{@render f({ a: 1 })}
