<script>
	import { mount } from 'svelte';
	import Case from './Case.svelte';

	function attempt() {
		try {
			mount(Case, { target: document.createElement('div') });
			console.log('mounted');
		} catch (e) {
			console.log(e.name);
		}
	}
</script>

<button onclick={attempt}>mount</button>
