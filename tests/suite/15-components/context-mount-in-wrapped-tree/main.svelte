<script>
	import { mount, setContext } from 'svelte';
	import Outer from './Outer.svelte';
	import Read from './Read.svelte';

	function go() {
		const target = document.createElement('div');
		mount((...args) => {
			setContext('k', 'set');
			return Outer(...args);
		}, { target });
		mount(Read, { target, props: { name: 'other' } });
	}
</script>

<button onclick={go}>go</button>
