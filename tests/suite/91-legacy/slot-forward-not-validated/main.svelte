<script>
	import Child from './Child.svelte';
	let n = 'x';
</script>

<slot slot="a" />
<div><slot name="b" slot="b" /></div>
<Child><slot name="c" slot="x" /><slot name="d" slot="x" /></Child>
<Child><slot name="e" slot={n} /></Child>
