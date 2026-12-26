<script>
	import { J } from './lib.js';
</script>

{#snippet f([a, [b, c = a]], [[...d]] = [[1, 2]])}<i>{a} {b} {c} {J(d)}</i>{/snippet}{@render f([1, [2]])}{@render f([1, [2, 3]], [[4]])}
