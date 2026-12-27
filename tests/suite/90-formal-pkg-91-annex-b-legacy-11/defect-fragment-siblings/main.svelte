<script>
	import Child from './Child.svelte';
	let a = 'a';
</script>

<Child>{a}<svelte:fragment><b>b{a}</b></svelte:fragment><i>c{a}</i></Child><button onclick={() => { a = 'A' }}>x</button>
