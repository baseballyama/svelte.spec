<script>
	import Nested from './Nested.svelte';
	let thing = 'outer';
</script>

<Nested>
	<svelte:fragment slot="thing" let:thing><span>{thing}</span></svelte:fragment>
</Nested>
<p>{thing}</p>
