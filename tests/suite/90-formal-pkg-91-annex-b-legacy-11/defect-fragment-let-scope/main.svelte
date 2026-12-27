<script>
	import Child from './Child.svelte';
	let v = 'parent';
</script>

<Child><i>{v}</i><svelte:fragment let:v><b>{v}</b></svelte:fragment></Child><button onclick={() => { v = 'changed' }}>x</button>
