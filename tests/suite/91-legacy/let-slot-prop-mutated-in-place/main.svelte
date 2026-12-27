<svelte:options runes={false} />
<script>
	import Child from './Child.svelte';
	import Show from './Show.svelte';
	import Immutable from './Immutable.svelte';
</script>

<Child let:o>
	<p>{o.a}</p>
	<Show value={o.a} />
	<p slot="named" let:o>{o.a}</p>
</Child>
<Immutable />
