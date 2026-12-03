<script>
	import Child from './Child.svelte';
	let answer = $state('parent');
</script>

<Child bind:answer />
<span>{answer}</span>
