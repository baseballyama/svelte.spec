<script>
	import { mount } from 'svelte';
	import Bad from './Bad.svelte';

	let message = $state('');

	function attempt() {
		try {
			mount(Bad, { target: document.createElement('div') });
			message = 'mounted';
		} catch (e) {
			message = e instanceof ReferenceError ? 'ReferenceError' : String(e);
		}
	}
</script>

<button onclick={attempt}>mount</button>
<output>{message}</output>
