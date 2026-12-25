<script>
	import { mount } from 'svelte';
	import Read from './Read.svelte';

	const target = document.createElement('div');
	mount(Read, { target, props: { name: 'inherits' } });
	mount(Read, { target, props: { name: 'option' }, context: new Map() });
</script>
