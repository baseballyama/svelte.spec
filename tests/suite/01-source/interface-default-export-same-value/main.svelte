<script>
	import Child from './Child.svelte';
	import A from './a.js';
	import B from './b.js';
	import * as ns from './Child.svelte';
</script>

<output>{Child === A} {A === B} {ns.default === Child}</output>
<A /><B />
