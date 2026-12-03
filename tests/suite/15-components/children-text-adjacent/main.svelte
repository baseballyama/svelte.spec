<script>
	import Child from './Child.svelte';
	let text = $state('content of the parent');
</script>

<button onclick={() => (text = 'changed')}>change</button>
<Child>{text}</Child>
