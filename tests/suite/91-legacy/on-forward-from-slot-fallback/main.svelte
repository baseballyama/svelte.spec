<script>
	import Nested from './Nested.svelte';
</script>

<Nested>Hello</Nested>
<Nested on:click={() => console.log('forwarded')} />
