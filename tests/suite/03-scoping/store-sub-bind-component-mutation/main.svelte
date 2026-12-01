<script>
	import { logged } from './store.js';
	import Child from './Child.svelte';
	const form = logged({ count: 0 }, 'form');
</script>

<Child bind:form={$form} />
<p>{$form.count}</p>
