<script>
	import { setContext, mount } from 'svelte';
	import Child from './Child.svelte';
	setContext('k', 'main');

	// mounted during the initialization of this component, into a detached element
	const host = document.createElement('div');
	mount(Child, { target: host });
	const content = host.textContent;
</script>

<output>{content}</output>
