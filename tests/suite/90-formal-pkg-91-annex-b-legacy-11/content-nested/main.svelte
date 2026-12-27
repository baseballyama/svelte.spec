<script>
	import Child from './Child.svelte';
	let a = 'a';
</script>

<Child let:v let:w={outer}>{v}{outer}<Child let:v>{v}{outer}{a}</Child></Child><button onclick={() => { a = 'b' }}>x</button>
