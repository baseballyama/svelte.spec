<script>
	import Child from './Child.svelte';

	let message = $state('hello');
	let count = $state(0);
</script>

<button onclick={() => count++}>{count}</button>
<button onclick={() => (message = message === 'hello' ? 'goodbye' : 'hello')}>{message}</button>

{#if count < 2 && message === 'hello'}
	<Child {count} {message} />
{/if}
