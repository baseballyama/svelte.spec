<script>
	import { setContext } from 'svelte';
	import Child from './Child.svelte';
	setContext('key', 'hello');
	let fail = $state(false);
	function attachment(node) {
		console.log('attachment ' + node.localName);
	}
</script>

<svelte:boundary>
	<Child />
	{#snippet failed(error)}
		<Child {error} />
		<div {@attach attachment}>oops!</div>
	{/snippet}
</svelte:boundary>
