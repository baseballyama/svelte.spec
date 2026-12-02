<script>
	import Child from './Child.svelte';
	let actions = $state({ text: (node) => (node.textContent = 'state') });
</script>

<div use:actions?.text></div>
<div use:actions.missing?.text></div>
<div use:actions?.missing?.text></div>
<Child actions={{ text: (node) => (node.textContent = 'prop') }} />
<Child actions={null} />
