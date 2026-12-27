<script>
	import Child from './Child.svelte';
	let a = 'a';
</script>

<Child><p title={a} slot="x" lang="en">{a}</p><custom-e slot="y"></custom-e></Child><button onclick={() => { a = 'b' }}>x</button>
