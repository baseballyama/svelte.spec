<script>
	import { none } from './lib.js';
</script>

{#snippet f(a = none.x, { b = none.x, c: [d = none.x] } = none.x)}<i>[{a}][{b}][{d}]</i>{/snippet}{@render f(1, { b: 2, c: [3] })}{@render f(null, { b: null, c: [null] })}{@render f('', { b: false, c: '0' === '0' ? [0] : [] })}
